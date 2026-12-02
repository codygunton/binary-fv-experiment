import ZesuExec.Fn.BaDetect.Runs
import ZesuExec.Sym.Compose
import ZesuExec.Vc.Assemble

/-!
# `detectAndRecord`: assertions, callees, budgets and plan of the multi-entry region

Every region cut asserts `Core` (the entry's `Pre`, rodata, presence, memory outside `Fp σ`
unchanged, `sp`/`s0`/`s3`/`s5`, the saved registers and the frame words the region reads) and,
except right after a call that leaves a map slot in flux, `Heaped σ m noEx noEx`. The rest is
per cut: the iterator state over `evm_state` (`s1` the next slot; a used slot `j` is account
`j`, `Acc`), the account's storage map and loop index `s10` (`Sto`), and what a call returned.

Budgets: `(ecap - s1) · PA` for the accounts not started plus a constant per cut; inside account
`j` the storage loop's `Ri s10` (`PS` per slot) plus a constant (`PS`, `Ri`, `PA` below).

The plan lists the entry cut, the region's 14 map cut points, the epilogue join and the seven
hand-placed cuts. The other 129 cut points are not in the plan yet: a leaf that reaches one is
open.

The plan is over any image `img` (`σ : Sig img` carries the callees' contracts at `img`), its
runs over the function's own `image` (programme plan S38.5).
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap

variable {img : Image}

def noEx : Nat → Prop := fun _ => False

/-! ## What every cut of the region keeps -/

/-- `ra, s0, s1, s2, …, s11`, saved at `fb + 0x818 - 8 q`. -/
def savedReg : List (Fin 32) := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Saved (σ : Sig img) (m : Machine) : Prop :=
  ∀ q < 13, FrameU64 m σ.fb (0x818 - 8 * q) (σ.m.reg (savedReg.getD q 0))

/-- The frame words the region reads: `&committed`, `&committed_storage`, `ctx`, and the
allocator object `{ctx, vtable}` copied from `self`. -/
def Slots (σ : Sig img) (m : Machine) : Prop :=
  FrameU64 m σ.fb 0x138 σ.hK ∧ FrameU64 m σ.fb 0x128 σ.hC ∧ FrameU64 m σ.fb 0x140 σ.ctx ∧
  FrameU64 m σ.fb 0x148 (rd σ.m σ.self 0 8) ∧ FrameU64 m σ.fb 0x150 (w vtable)

def Core (σ : Sig img) (m : Machine) : Prop :=
  Pre σ ∧ RodataLoaded img m ∧ Preserved σ.m m ∧ SameOutside (Fp σ) σ.m m ∧
  m.reg 2 = σ.fb ∧ m.reg 8 = σ.fp ∧ m.reg 19 = σ.self ∧ m.reg 21 = σ.fp - w 0x128 ∧
  Saved σ m ∧ Slots σ m

/-- Some live list with `Heap` and the tracker maps in order (exceptions `exA`, `exW`). -/
def Heaped (σ : Sig img) (m : Machine) (exA exW : Nat → Prop) : Prop :=
  ∃ L, σ.A.Heap L m ∧ TrackOkX σ L m exA exW

/-! ## Budgets per slot and per account -/

/-- One storage slot: `getOrPut`, `getOrPutContext`, 200 instructions. -/
def PS : Nat := 2 * hmBound + 200
/-- What is left of the storage loop with next index `k` (at most `2^31` slots). -/
def Ri (k : Nat) : Nat := (2 ^ 31 - k) * PS + 200
/-- One account: the storage loop, `put`, `getIndex`, `memset`, 400 instructions. -/
def PA : Nat := 2 ^ 31 * PS + 4 * hmBound + 400

/-- The next slot of the `evm_state` iterator (`s1`). -/
abbrev ix (m : Machine) : Nat := (m.reg 9).toNat
/-- The storage loop's next index (`s10`). -/
abbrev sk (m : Machine) : Nat := (m.reg 26).toNat

/-- The capacity word of the map whose metadata pointer is `md`. -/
def capAt (mm : Machine) (md : Word) : Nat := (rd mm (md - w 24) 16 4).toNat

/-! ## Result words in the frame (`fb`-relative) -/

/-- `committed_storage.getOrPut`'s result at `fp - 0xf8`. -/
def errC (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x740 2
def vptrC (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x730 8
def fndC (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x738 1
/-- The inner `getOrPutContext`'s result at `fp - 0x90`. -/
def errU (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x7a8 2
def vptrU (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x798 8
/-- `getIndex`'s `?usize` at `fp - 0x90`. -/
def fndI (σ : Sig img) (m : Machine) : Word := rd m σ.fb 0x798 1
def idxI (σ : Sig img) (m : Machine) : Nat := (rd m σ.fb 0x790 8).toNat

/-- The fresh slot a successful `getOrPut` left (not yet a map). -/
def exF (σ : Sig img) (m : Machine) (i : Nat) : Prop :=
  errC σ m = 0 ∧ fndC σ m = 0 ∧ inner σ m i = vptrC σ m

/-! ## Assertion pieces -/

/-- Account `j` of `evm_state` is being processed (`s1 = j + 1`). -/
def Acc (σ : Sig img) (m : Machine) (j : Nat) : Prop :=
  σ.emd ≠ 0 ∧ j < σ.ecap ∧ Used σ.m σ.H j ∧ m.reg 9 = w (j + 1)

abbrev smd (σ : Sig img) (j : Nat) : Word := mdp σ.m (σ.sh j)
abbrev scap (σ : Sig img) (j : Nat) : Nat := cap σ.m (σ.sh j)

/-- `s8`, `s9`: account `j`'s storage metadata and size. -/
def Sto (σ : Sig img) (m : Machine) (j : Nat) : Prop :=
  m.reg 24 = smd σ j ∧ m.reg 25 = w (size σ.m (σ.sh j))

/-- Slot `k` of account `j`'s storage is being processed (`s10 = k + 1`). -/
def Slot (σ : Sig img) (m : Machine) (j k : Nat) : Prop :=
  smd σ j ≠ 0 ∧ k < scap σ j ∧ m.reg 26 = w (k + 1)

def ctxHdr (σ : Sig img) : Word × Nat := (σ.H, 16)
def frm (σ : Sig img) : Word × Nat := (σ.fb, frameN)

/-! ## Assertions -/

def AE (σ : Sig img) (m : Machine) : Prop := m = σ.m ∧ Pre σ

def A110 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x259c ∧ σ.emd ≠ 0 ∧
    m.reg 10 = σ.emd ∧ m.reg 23 = σ.ctx ∧ ix m ≤ σ.ecap

def A12c (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x25b8 ∧ σ.emd = 0 ∧
    m.reg 10 = 0 ∧ m.reg 23 = σ.ctx

def A144 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x25d0 ∧ σ.emd ≠ 0 ∧
    m.reg 10 = σ.emd ∧ ix m < σ.ecap ∧ m.reg 15 = m.reg 9 ∧ m.reg 14 = w σ.ecap ∧
    m.reg 23 = σ.ctx

def A16c (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x25f8 ∧ σ.emd ≠ 0 ∧
    m.reg 10 = σ.emd ∧ m.reg 23 = σ.ctx ∧ ∃ j, j < σ.ecap ∧ m.reg 9 = w (j + 1) ∧
      m.reg 11 = σ.emd + w j ∧
      m.reg 13 = w (0xc0 * j + 0x68) ∧ m.reg 12 = w (20 * j) ∧ m.reg 14 = w (σ.ecap - j)

def A1a0 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x262c ∧ m.reg 23 = σ.ctx ∧
    ∃ j, Acc σ m j ∧ m.reg 10 = σ.acct j + w 0x68 ∧ m.reg 11 = keyAt acctLay σ.m σ.H j

def A248 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x26d4 ∧
    ∃ j, Acc σ m j ∧ Sto σ m j

/-- The storage loop head (`pc` is `BAD+0x26d8` or `BAD+0x26dc`). -/
def ALoop (pc : Nat) (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = pc ∧
    ∃ j, Acc σ m j ∧ Sto σ m j ∧ sk m ≤ 2 ^ 31 ∧ (smd σ j ≠ 0 → sk m ≤ scap σ j)

def A25c (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x26e8 ∧ m.reg 23 = σ.ctx ∧
    ∃ j, Acc σ m j ∧ Sto σ m j ∧ smd σ j ≠ 0 ∧ sk m ≤ scap σ j

def A2a4 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x2730 ∧ m.reg 23 = σ.ctx ∧
    ∃ j k, Acc σ m j ∧ Sto σ m j ∧ Slot σ m j k ∧ m.reg 10 = smd σ j + w k ∧
      m.reg 18 = w (0x70 * k) ∧ m.reg 27 = w (0x20 * k) ∧ m.reg 11 = w (scap σ j - k)

def A2d0 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x275c ∧
    ∃ j k, Acc σ m j ∧ Sto σ m j ∧ Slot σ m j k ∧ Used σ.m (σ.sh j) k ∧
      m.reg 18 = valAt storLay σ.m (σ.sh j) k ∧ m.reg 27 = w (0x20 * k)

/-- After `committed_storage.getOrPut` (`pc` is `BAD+0x2780` or, with success, `BAD+0x278c`). -/
def AGop (pc : Nat) (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m (exF σ m) noEx ∧ m.pc.toNat = pc ∧
    ∃ j k, Acc σ m j ∧ Sto σ m j ∧ Slot σ m j k ∧ Used σ.m (σ.sh j) k ∧
      m.reg 18 = valAt storLay σ.m (σ.sh j) k ∧ m.reg 27 = w (0x20 * k) ∧
      m.reg 23 = keysP σ.m (σ.sh j) ∧
      (errC σ m = 0 → mdp m σ.hC ≠ 0 ∧ ∃ i, i < cap m σ.hC ∧ Used m σ.hC i ∧ vptrC σ m = inner σ m i)

def A300 (σ : Sig img) (m : Machine) : Prop := AGop (addr% BAD + 0x278c) σ m ∧ errC σ m = 0

/-- After the inner `getOrPutContext` (`pc` is `BAD+0x27dc` or, with success, `BAD+0x27e4`). -/
def AGu (pc : Nat) (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = pc ∧
    (∃ j k, Acc σ m j ∧ Sto σ m j ∧ Slot σ m j k) ∧
    (errU σ m = 0 → ∃ i, Live σ m noEx i ∧ mdp m (inner σ m i) ≠ 0 ∧ ∃ i2,
      i2 < cap m (inner σ m i) ∧ Used m (inner σ m i) i2 ∧
      vptrU σ m = valAt slotLay m (inner σ m i) i2)

def A358 (σ : Sig img) (m : Machine) : Prop := AGu (addr% BAD + 0x27e4) σ m ∧ errU σ m = 0

def A3cc (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x2858 ∧ m.reg 23 = σ.ctx ∧
    ∃ j, Acc σ m j

/-- After `committed_storage.getIndex` (`pc` is `BAD+0x287c` or, found, `BAD+0x2884`). -/
def AIdx (pc : Nat) (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = pc ∧ m.reg 23 = σ.ctx ∧ (∃ j, Acc σ m j) ∧
    m.reg 18 = mdp m σ.hC ∧
    (fndI σ m ≠ 0 → mdp m σ.hC ≠ 0 ∧ idxI σ m < cap m σ.hC ∧ Used m σ.hC (idxI σ m))

def A3f8 (σ : Sig img) (m : Machine) : Prop := AIdx (addr% BAD + 0x2884) σ m ∧ fndI σ m ≠ 0

def A418 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x28a4 ∧ m.reg 23 = σ.ctx ∧
    (∃ j, Acc σ m j) ∧ ∃ i, Live σ m noEx i ∧ m.reg 18 = inner σ m i ∧
      m.reg 10 = mdp m (inner σ m i) ∧ m.reg 10 ≠ 0

def A428 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ m.pc.toNat = addr% BAD + 0x28b4 ∧ m.reg 23 = σ.ctx ∧ (∃ j, Acc σ m j) ∧
    ∃ i, Heaped σ m noEx (· = i) ∧ Live σ m noEx i ∧ m.reg 18 = inner σ m i ∧
      mdp m (inner σ m i) ≠ 0 ∧ ∀ t < cap m (inner σ m i), mb m (inner σ m i) t = 0

def A458 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x28e4 ∧ m.reg 23 = σ.ctx ∧
    σ.emd ≠ 0 ∧ ix m ≤ σ.ecap

def A468 (σ : Sig img) (m : Machine) : Prop :=
  Core σ m ∧ Heaped σ m noEx noEx ∧ m.pc.toNat = addr% BAD + 0x28f4

/-! ## Budgets -/

/-- The function's bound (draft: both iterations over `evm_state` at `PA` per slot). -/
def bound (σ : Sig img) : Nat := 2 * (σ.ecap + 1) * PA + 2 ^ 40

abbrev acc (σ : Sig img) (m : Machine) : Nat := (σ.ecap - ix m) * PA

/-! ## Callees -/

def kPut : Callee (Sig img) img where
  X := List (Word × Nat)
  entry := addr% HmPutKA
  bound := hmBound
  Pre := fun σ L m => MapPre σ.A knownLay L (m.reg 10) (m.reg 11) m ∧ Present m (m.reg 12) 20 ∧
    Present m (m.reg 13) 0x50 ∧ m.reg 10 ≠ 0
  Post := fun σ L m m' => (Returns m m' ∧ SameOutside (MapFoot σ.A knownLay L (m.reg 10) 0 0 m) m m' ∧
    HeapStep σ.A knownLay L (m.reg 10) m m' ∧ Wf knownLay m' (m.reg 10)) ∧ Preserved m m'
  spec := fun σ L m hpc hpre => Reaches.preserve (σ.hput L m hpc hpre)

def kGcs : Callee (Sig img) img where
  X := List (Word × Nat)
  entry := addr% HmGopCS
  bound := hmBound
  Pre := fun σ L m => MapPre σ.A csLay L (m.reg 11) (m.reg 12) m ∧ Present m (m.reg 13) 20 ∧
      Present m (m.reg 10) 32 ∧ RamRange (m.reg 10) 32 ∧
      (∀ a, InRange (m.reg 10) 32 a → ¬ σ.A.Arena a ∧ ¬ InRange (m.reg 2 - w hmStk) hmStk a ∧
        ¬ InRange (m.reg 11) 16 a)
  Post := fun σ L m m' => (Returns m m' ∧
      SameOutside (MapFoot σ.A csLay L (m.reg 11) (m.reg 10) 32 m) m m' ∧
      HeapStep σ.A csLay L (m.reg 11) m m' ∧ Wf csLay m' (m.reg 11) ∧
      (rd m' (m.reg 10) 24 2 = 0 → ∃ i, GopRes csLay m' (m.reg 11) (m.reg 10) i ∧
        ValsFrom csLay m m' (m.reg 11) (fun j => j = i ∧ rd m' (m.reg 10) 16 1 = 0)) ∧
      (rd m' (m.reg 10) 24 2 ≠ 0 → ValsFrom csLay m m' (m.reg 11) (fun _ => False))) ∧
    Preserved m m'
  spec := fun σ L m hpc hpre => Reaches.preserve (σ.hgcs L m hpc hpre)

def kGu : Callee (Sig img) img where
  X := List (Word × Nat)
  entry := addr% HmGopU
  bound := hmBound
  Pre := fun σ L m => MapPre σ.A slotLay L (m.reg 11) (m.reg 12) m ∧
      Present m (m.reg 10) 32 ∧ RamRange (m.reg 10) 32 ∧
      (∀ a, InRange (m.reg 10) 32 a → ¬ σ.A.Arena a ∧ ¬ InRange (m.reg 2 - w hmStk) hmStk a ∧
        ¬ InRange (m.reg 11) 16 a)
  Post := fun σ L m m' => (Returns m m' ∧
      SameOutside (MapFoot σ.A slotLay L (m.reg 11) (m.reg 10) 32 m) m m' ∧
      HeapStep σ.A slotLay L (m.reg 11) m m' ∧ Wf slotLay m' (m.reg 11) ∧
      (rd m' (m.reg 10) 24 2 = 0 → ∃ i, GopRes slotLay m' (m.reg 11) (m.reg 10) i)) ∧
    Preserved m m'
  spec := fun σ L m hpc hpre => Reaches.preserve (σ.hgu L m hpc hpre)

def kIdx : Callee (Sig img) img where
  entry := addr% HmIdxA
  bound := hmBound
  Pre := fun _ _ m => Wf csLay m (m.reg 11) ∧ StackOk m hmStk ∧ RetAligned m ∧
      Present m (m.reg 12) 20 ∧ Present m (m.reg 10) 16 ∧ RamRange (m.reg 10) 16 ∧
      ∀ a, InRange (m.reg 10) 16 a → ¬ InRange (m.reg 2 - w hmStk) hmStk a
  Post := fun _ _ m m' => (Returns m m' ∧
      SameOutside (fun a => InRange (m.reg 2 - w hmStk) hmStk a ∨ InRange (m.reg 10) 16 a) m m' ∧
      (rd m' (m.reg 10) 8 1 ≠ 0 → mdp m (m.reg 11) ≠ 0 ∧
        (rd m' (m.reg 10) 0 8).toNat < cap m (m.reg 11) ∧
        Used m (m.reg 11) (rd m' (m.reg 10) 0 8).toNat)) ∧ Preserved m m'
  spec := fun σ _ m hpc hpre => Reaches.preserve (σ.hidx csLay rfl rfl m hpc hpre)

def kMemset : Callee (Sig img) img where
  entry := Memset.entry
  bound := Memset.bound
  Pre := fun _ _ => Memset.Pre
  Post := fun _ _ m m' => Memset.Post m m' ∧ Preserved m m'
  spec := fun σ _ m hpc hpre => Reaches.preserve (σ.hms m hpc hpre)

def calleeAt (r : Nat) : Option (Callee (Sig img) img) :=
  if r = addr% BAD + 0x26d4 ∨ r = addr% BAD + 0x2858 then some kPut
  else if r = addr% BAD + 0x2780 then some kGcs
  else if r = addr% BAD + 0x27dc then some kGu
  else if r = addr% BAD + 0x287c then some kIdx
  else if r = addr% BAD + 0x28b4 then some kMemset
  else none

/-! ## Cuts -/

def cE : Cut (Sig img) := ⟨entry, SE, AE, fun σ m => entryEnv m [(m.reg 2 - w frameN, frameN), (σ.self, 0x88)],
  fun σ _ => bound σ⟩
def c110 : Cut (Sig img) := ⟨addr% BAD + 0x259c, S110, A110,
  fun σ m => entryEnv m [frm σ, ctxHdr σ, (blk σ.m σ.H, 24 + σ.ecap)], fun σ m => acc σ m + 100⟩
def c12c : Cut (Sig img) := ⟨addr% BAD + 0x25b8, S12c, A12c,
  fun σ m => entryEnv m [frm σ, ctxHdr σ], fun _ _ => 40⟩
def c144 : Cut (Sig img) := ⟨addr% BAD + 0x25d0, SF, A144, fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + 70⟩
def c16c : Cut (Sig img) := ⟨addr% BAD + 0x25f8, S16c, A16c,
  fun σ m => (entryEnv m [frm σ, (blk σ.m σ.H, 24 + σ.ecap)]).setVars 40 (fun _ => m.reg 11 - σ.emd),
  fun σ m => (σ.ecap + 1 - ix m) * PA + 50⟩
def c1a0 : Cut (Sig img) := ⟨addr% BAD + 0x262c, S1a0, A1a0,
  fun σ m => entryEnv m [frm σ, (m.reg 10 - w 0x68, 0xc0), (m.reg 11, 20)],
  fun σ m => acc σ m + PA⟩
def c248 : Cut (Sig img) := ⟨addr% BAD + 0x26d4, SF, A248, fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + 2 ^ 31 * PS + 3 * hmBound + 300⟩
def c24c : Cut (Sig img) := ⟨addr% BAD + 0x26d8, SF, ALoop (addr% BAD + 0x26d8), fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + Ri (sk m) + 3⟩
def c250 : Cut (Sig img) := ⟨addr% BAD + 0x26dc, SF, ALoop (addr% BAD + 0x26dc), fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + Ri (sk m)⟩
def c25c : Cut (Sig img) := ⟨addr% BAD + 0x26e8, S25c, A25c,
  fun σ m => entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))],
  fun σ m => acc σ m + Ri (sk m) - 3⟩
def c2a4 : Cut (Sig img) := ⟨addr% BAD + 0x2730, S2a4, A2a4,
  fun σ m => (entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24))]).setVars 40
    (fun _ => m.reg 10 - m.reg 24),
  fun σ m => acc σ m + Ri (sk m) + PS - 20⟩
def c2d0 : Cut (Sig img) := ⟨addr% BAD + 0x275c, S2d0, A2d0,
  fun σ m => entryEnv m [frm σ, (m.reg 24 - w 24, 24 + capAt σ.m (m.reg 24)), (m.reg 18, 0x70)],
  fun σ m => acc σ m + Ri (sk m) + PS - 30⟩
def c2f4 : Cut (Sig img) := ⟨addr% BAD + 0x2780, SF, AGop (addr% BAD + 0x2780), fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + Ri (sk m) + PS - 50 - hmBound⟩
def c300 : Cut (Sig img) := ⟨addr% BAD + 0x278c, S300, A300,
  fun σ m => entryEnv m [frm σ, (vptrC σ m, 16), (m.reg 23, 32 * capAt σ.m (m.reg 24)), (m.reg 18, 0x70)],
  fun σ m => acc σ m + Ri (sk m) + PS - 53 - hmBound⟩
def c350 : Cut (Sig img) := ⟨addr% BAD + 0x27dc, SF, AGu (addr% BAD + 0x27dc), fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + Ri (sk m) + PS - 80 - 2 * hmBound⟩
def c358 : Cut (Sig img) := ⟨addr% BAD + 0x27e4, S358, A358,
  fun σ m => entryEnv m [frm σ, (vptrU σ m, 32)],
  fun σ m => acc σ m + Ri (sk m) + PS - 82 - 2 * hmBound⟩
def c3cc : Cut (Sig img) := ⟨addr% BAD + 0x2858, S3cc, A3cc,
  fun σ m => entryEnv m [frm σ, (σ.self, 0x88)], fun σ m => acc σ m + 2 * hmBound + 200⟩
def c3f0 : Cut (Sig img) := ⟨addr% BAD + 0x287c, SF, AIdx (addr% BAD + 0x287c), fun σ m => entryEnv m [frm σ],
  fun σ m => acc σ m + hmBound + 150⟩
def c3f8 : Cut (Sig img) := ⟨addr% BAD + 0x2884, S3f8, A3f8,
  fun σ m => entryEnv m [frm σ, (blk m σ.hC, 24 + cap m σ.hC), (valsP m σ.hC, cap m σ.hC * 16)],
  fun σ m => acc σ m + hmBound + 148⟩
def c418 : Cut (Sig img) := ⟨addr% BAD + 0x28a4, S418, A418,
  fun σ m => entryEnv m [frm σ, (m.reg 10 - w 24, 24 + capAt m (m.reg 10)), (m.reg 18, 16)],
  fun σ m => acc σ m + 150⟩
def c428 : Cut (Sig img) := ⟨addr% BAD + 0x28b4, S428, A428,
  fun σ m => entryEnv m [frm σ, (m.reg 18, 16), (rd m (m.reg 18) 0 8 - w 24, 24 + capAt m (rd m (m.reg 18) 0 8))],
  fun σ m => acc σ m + 130⟩
def c458 : Cut (Sig img) := ⟨addr% BAD + 0x28e4, S458, A458,
  fun σ m => entryEnv m [frm σ, ctxHdr σ], fun σ m => acc σ m + 110⟩
def c468 : Cut (Sig img) := ⟨addr% BAD + 0x28f4, SF, A468, fun σ m => entryEnv m [frm σ], fun _ _ => 25⟩

def leavesAt (pc : Nat) : List Leaf :=
  if pc = entry then runE_leaves
  else if pc = addr% BAD + 0x259c then run110_leaves
  else if pc = addr% BAD + 0x25b8 then run12c_leaves
  else if pc = addr% BAD + 0x25d0 then run144_leaves
  else if pc = addr% BAD + 0x25f8 then run16c_leaves
  else if pc = addr% BAD + 0x262c then run1a0_leaves
  else if pc = addr% BAD + 0x26d4 then run248_leaves
  else if pc = addr% BAD + 0x26d8 then run24c_leaves
  else if pc = addr% BAD + 0x26dc then run250_leaves
  else if pc = addr% BAD + 0x26e8 then run25c_leaves
  else if pc = addr% BAD + 0x2730 then run2a4_leaves
  else if pc = addr% BAD + 0x275c then run2d0_leaves
  else if pc = addr% BAD + 0x2780 then run2f4_leaves
  else if pc = addr% BAD + 0x278c then run300_leaves
  else if pc = addr% BAD + 0x27dc then run350_leaves
  else if pc = addr% BAD + 0x27e4 then run358_leaves
  else if pc = addr% BAD + 0x2858 then run3cc_leaves
  else if pc = addr% BAD + 0x287c then run3f0_leaves
  else if pc = addr% BAD + 0x2884 then run3f8_leaves
  else if pc = addr% BAD + 0x28a4 then run418_leaves
  else if pc = addr% BAD + 0x28b4 then run428_leaves
  else if pc = addr% BAD + 0x28e4 then run458_leaves
  else if pc = addr% BAD + 0x28f4 then run468_leaves
  else []

def vcPlan (img : Image) : Plan (Sig img) img where
  cuts := [cE, c110, c12c, c144, c16c, c1a0, c248, c24c, c250, c25c, c2a4, c2d0, c2f4, c300, c350,
    c358, c3cc, c3f0, c3f8, c418, c428, c458, c468]
  fuel := 300
  leaves := leavesAt
  callee := calleeAt
  Post := Post

zesu_plan BAD (img) over image := vcPlan img

end ZesuExec.Fn.BaDetect
