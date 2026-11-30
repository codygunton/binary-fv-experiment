import ZesuExec.Fn.Entry.Spec
import ZesuExec.Fn.Alloc.NonVacuous
import ZesuExec.Fn.SvcSteps
import ZesuExec.Sym.SmartLemmas
import ZesuExec.Image.Names

/-!
# The entry chain to the call of `root.guestMain` (plan S19)

`start_call : Spec zesuImage entry 32 StartPre GuestCall`: the 32 instructions of `_start`,
`_zisk_main` and `root.main` up to `root.guestMain`'s entry, one `stp` per instruction (the
`.init_array` loop test `bgeu s1, s0` is decided: both are `__fini_array_end+0x0`). The machine at the call
is `callM R M` for the start registers `R` and memory `M`. `alloc_initM`: its allocator bytes are
those of S13's non-vacuity machine `Alloc.initM`. `start_spec`, the top-level theorem, composes
`start_call` with any contract of `guestMain`.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

/-! ## The 32 instructions -/

theorem f_800f5b30 : fetchI zesuImage addr% _start = some (.auipc 3 0x2033a) := by decide +kernel
theorem f_800f5b34 : fetchI zesuImage addr% _start + 0x4 = some (.addi 3 3 0x4d0) := by decide +kernel
theorem f_800f5b38 : fetchI zesuImage addr% _start + 0x8 = some (.auipc 2 0x2030a) := by decide +kernel
theorem f_800f5b3c : fetchI zesuImage addr% _start + 0xc = some (.addi 2 2 0x4c8) := by decide +kernel
theorem f_800f5b40 : fetchI zesuImage addr% _start + 0x10 = some (.auipc 1 0) := by decide +kernel
theorem f_800f5b44 : fetchI zesuImage addr% _start + 0x14 = some (.jalr 1 1 0x058) := by decide +kernel
theorem f_800f5b98 : fetchI zesuImage addr% _zisk_main = some (.addi 2 2 0xfe0) := by decide +kernel
theorem f_800f5b9c : fetchI zesuImage addr% _zisk_main + 0x4 = some (.sd 2 1 0x018) := by decide +kernel
theorem f_800f5ba0 : fetchI zesuImage addr% _zisk_main + 0x8 = some (.sd 2 8 0x010) := by decide +kernel
theorem f_800f5ba4 : fetchI zesuImage addr% _zisk_main + 0xc = some (.sd 2 9 0x008) := by decide +kernel
theorem f_800f5ba8 : fetchI zesuImage addr% _zisk_main + 0x10 = some (.sd 2 18 0) := by decide +kernel
theorem f_800f5bac : fetchI zesuImage addr% _zisk_main + 0x14 = some (.auipc 10 0x2043e) := by decide +kernel
theorem f_800f5bb0 : fetchI zesuImage addr% _zisk_main + 0x18 = some (.auipc 11 0x2043e) := by decide +kernel
theorem f_800f5bb4 : fetchI zesuImage addr% _zisk_main + 0x1c = some (.lui 12 0x00800) := by decide +kernel
theorem f_800f5bb8 : fetchI zesuImage addr% _zisk_main + 0x20 = some (.auipc 13 0x2043e) := by decide +kernel
theorem f_800f5bbc : fetchI zesuImage addr% _zisk_main + 0x24 = some (.addi 11 11 0x518) := by decide +kernel
theorem f_800f5bc0 : fetchI zesuImage addr% _zisk_main + 0x28 = some (.sd 10 11 0x50c) := by decide +kernel
theorem f_800f5bc4 : fetchI zesuImage addr% _zisk_main + 0x2c = some (.auipc 10 0x23) := by decide +kernel
theorem f_800f5bc8 : fetchI zesuImage addr% _zisk_main + 0x30 = some (.add 11 11 12) := by decide +kernel
theorem f_800f5bcc : fetchI zesuImage addr% _zisk_main + 0x34 = some (.auipc 12 0x23) := by decide +kernel
theorem f_800f5bd0 : fetchI zesuImage addr% _zisk_main + 0x38 = some (.addi 8 10 0xab4) := by decide +kernel
theorem f_800f5bd4 : fetchI zesuImage addr% _zisk_main + 0x3c = some (.addi 9 12 0xaac) := by decide +kernel
theorem f_800f5bd8 : fetchI zesuImage addr% _zisk_main + 0x40 = some (.sd 13 11 0x508) := by decide +kernel
theorem f_800f5bdc : fetchI zesuImage addr% _zisk_main + 0x44 = some (.bgeu 9 8 0x014) := by decide +kernel
theorem f_800f5bf0 : fetchI zesuImage addr% _zisk_main + 0x58 = some (.auipc 1 0xfff4c) := by decide +kernel
theorem f_800f5bf4 : fetchI zesuImage addr% _zisk_main + 0x5c = some (.jalr 1 1 0x2f0) := by decide +kernel
theorem f_80041ee0 : fetchI zesuImage addr% main = some (.addi 2 2 0xff0) := by decide +kernel
theorem f_80041ee4 : fetchI zesuImage addr% main + 0x4 = some (.sd 2 1 0x008) := by decide +kernel
theorem f_80041ee8 : fetchI zesuImage addr% main + 0x8 = some (.sd 2 8 0) := by decide +kernel
theorem f_80041eec : fetchI zesuImage addr% main + 0xc = some (.addi 8 2 0x010) := by decide +kernel
theorem f_80041ef0 : fetchI zesuImage addr% main + 0x10 = some (.auipc 1 0xffffb) := by decide +kernel
theorem f_80041ef4 : fetchI zesuImage addr% main + 0x14 = some (.jalr 1 1 0x9e8) := by decide +kernel

/-! ## One instruction at a time -/

/-- Every RAM byte of `mem` present (`ZiskRam` of a machine with memory `mem`). -/
def Pres (mem : Word → Option Byte) : Prop :=
  ∀ a : Word, Layout.ramLo ≤ a.toNat → a.toNat < Layout.ramHi → (mem a).isSome

theorem writeBytes_isSome {mem : Word → Option Byte} {x : Word} (h : (mem x).isSome) :
    ∀ {a : Nat} {v : Word} {n : Nat}, (writeBytes mem a v n x).isSome
  | _, _, 0 => h
  | a, v, n + 1 => by
    simp only [writeBytes]
    split
    · rfl
    · exact writeBytes_isSome h

theorem pres_write {mem : Word → Option Byte} (h : Pres mem) {a : Nat} {v : Word} {n : Nat} :
    Pres (writeBytes mem a v n) := fun x h1 h2 => writeBytes_isSome (h x h1 h2)

theorem store_lit {R : Fin 32 → Word} {pc a v : Word} {M : Word → Option Byte} {n : Nat}
    (hP : Pres M) (hw : writable a.toNat n = true) :
    (⟨R, pc, M⟩ : Machine).store a n v = some ⟨R, pc, writeBytes M a.toNat v n⟩ := by
  have hw' : Layout.ramLo ≤ a.toNat ∧ a.toNat + n ≤ Layout.ramHi := by
    simpa [writable, inRange] using hw
  have hr : (readBytes M a.toNat n).isSome := readBytes_isSome_of fun t ht => by
    have hlt : a.toNat + t < 2 ^ 64 := by unfold Layout.ramHi at hw'; omega
    exact hP _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
  unfold Machine.store
  rw [if_pos ⟨hw, hr⟩]

/-- `regs` after writing `v` to `i`. -/
def upd (R : Fin 32 → Word) (i : Fin 32) (v : Word) : Fin 32 → Word :=
  fun j => if j = i then v else R j

theorem setReg_upd (m : Machine) (i : Fin 32) (v : Word) :
    m.setReg i v = if i.val = 0 then m else { m with regs := upd m.regs i v } := rfl

theorem upd_apply {R : Fin 32 → Word} {i j : Fin 32} {v : Word} :
    upd R i v j = if j = i then v else R j := rfl

theorem upd_same {R : Fin 32 → Word} {i : Fin 32} {v w : Word} :
    upd (upd R i v) i w = upd R i w := by
  funext j; simp only [upd]; split <;> rfl

theorem upd_swap {R : Fin 32 → Word} {i k : Fin 32} {v w : Word} (h : k < i) :
    upd (upd R i v) k w = upd (upd R k w) i v := by
  funext j; simp only [upd]
  by_cases hk : j = k
  · subst hk; rw [if_pos rfl, if_neg (Fin.ne_of_lt h), if_pos rfl]
  · rw [if_neg hk]; split <;> simp

theorem reach_lit {img : Image} {b pc : Nat} {Q : Machine → Prop} {R : Fin 32 → Word}
    {M : Word → Option Byte} {i : Instr} (hf : fetchI img pc = some i)
    (hmc : pc ≠ Layout.memcpyEntry ∧ pc < 2 ^ 64) (m' : Machine)
    (hx : (⟨R, BitVec.ofNat 64 pc, M⟩ : Machine).exec i = some m') (h : Reaches img b Q m') :
    Reaches img (b + 1) Q ⟨R, BitVec.ofNat 64 pc, M⟩ := by
  obtain ⟨k, m₂, hk, hr, hq⟩ := h
  have hpc : (BitVec.ofNat 64 pc).toNat = pc := by simp [Nat.mod_eq_of_lt hmc.2]
  have h1 : (BitVec.ofNat 64 pc).toNat ≠ Layout.memcpyEntry := by rw [hpc]; exact hmc.1
  have h2 : fetchI img (BitVec.ofNat 64 pc).toNat = some i := by rw [hpc]; exact hf
  exact ⟨1 + k, m₂, by omega, .step (next_exec (m := ⟨R, BitVec.ofNat 64 pc, M⟩) h1 h2 hx) hr, hq⟩

/-- One instruction at the literal `pc` of the fetch lemma `f`: the next machine is computed by
`simp` in stages (decode and registers; literal `BitVec` arithmetic; RAM stores; the `regs`
updates sorted by register) and then fixed by `rfl`. The stages are separate because one `simp`
call with every lemma builds a proof the kernel rejects (deep recursion). -/
macro "stp " f:ident : tactic => `(tactic| (
  refine reach_lit $f (by decide) ?_ ?_ ?_
  rotate_left
  · simp (config := { maxSteps := 4000000 }) only [Machine.exec, Machine.writeReg, setReg_upd,
      Machine.advance, Machine.sx, Machine.reg, Machine.jumpTo, Machine.storeFrom, Machine.branch,
      upd_apply, Fin.isValue, Fin.val_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) only [BitVec.reduceAppend,
      BitVec.reduceSignExtend, BitVec.reduceAdd, BitVec.reduceAnd, BitVec.reduceNot,
      BitVec.reduceULT, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      Bool.not_true, Bool.not_false]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 })
      (disch := first | decide | (repeat apply pres_write); assumption) only
      [store_lit]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) only [Option.map_some,
      Option.some.injEq, Machine.advance, BitVec.reduceAdd, BitVec.reduceToNat]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) (disch := decide) only
      [upd_same, upd_swap]
    rfl))

/-! ## The machine at `guestMain`'s entry -/

/-- The machine at the call of `guestMain`, from registers `R` and memory `M` at `_start`. -/
def callM (R : Fin 32 → Word) (M : Word → Option Byte) : Machine where
  regs := upd (upd (upd (upd (upd (upd (upd (upd (upd R 1 2147753720#64) 2 2688548816#64)
    3 2688745472#64) 8 2688548832#64) 9 2148632184#64) 10 2148633540#64) 11 2698199240#64)
    12 2148633548#64) 13 2689809336#64
  pc := 2147731672#64
  mem := writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes (writeBytes
    (writeBytes M 2688548856 (2148490056#64) 8) 2688548848 (R 8) 8) 2688548840 (R 9) 8)
    2688548832 (R 18) 8) 2689810616 (2689810632#64) 8) 2689810624 (2698199240#64) 8)
    2688548824 (2148490232#64) 8) 2688548816 (2148632184#64) 8

theorem run (R : Fin 32 → Word) (M : Word → Option Byte) (hP : Pres M) :
    Reaches zesuImage 32 (fun m => m = callM R M) ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ := by
  stp f_800f5b30
  stp f_800f5b34
  stp f_800f5b38
  stp f_800f5b3c
  stp f_800f5b40
  stp f_800f5b44
  stp f_800f5b98
  stp f_800f5b9c
  stp f_800f5ba0
  stp f_800f5ba4
  stp f_800f5ba8
  stp f_800f5bac
  stp f_800f5bb0
  stp f_800f5bb4
  stp f_800f5bb8
  stp f_800f5bbc
  stp f_800f5bc0
  stp f_800f5bc4
  stp f_800f5bc8
  stp f_800f5bcc
  stp f_800f5bd0
  stp f_800f5bd4
  stp f_800f5bd8
  stp f_800f5bdc
  stp f_800f5bf0
  stp f_800f5bf4
  stp f_80041ee0
  stp f_80041ee4
  stp f_80041ee8
  stp f_80041eec
  stp f_80041ef0
  stp f_80041ef4
  exact Reaches.done rfl

/-! ## Memory facts -/

theorem readBytes_congr {mem mem' : Word → Option Byte} : ∀ {a k : Nat},
    (∀ t < k, mem' (BitVec.ofNat 64 (a + t)) = mem (BitVec.ofNat 64 (a + t))) →
    readBytes mem' a k = readBytes mem a k
  | _, 0, _ => rfl
  | a, k + 1, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have hr := readBytes_congr (mem := mem) (mem' := mem') (a := a + 1) (k := k) fun t ht => by
      have := h (t + 1) (by omega)
      rwa [show a + (t + 1) = a + 1 + t by omega] at this
    simp only [readBytes, h0, hr]

theorem readBytes_write_miss {mem : Word → Option Byte} {a b k n : Nat} {w : Word}
    (hb : b + n ≤ 2 ^ 64) (ha : a + k ≤ 2 ^ 64) (h : a + k ≤ b ∨ b + n ≤ a) :
    readBytes (writeBytes mem b w n) a k = readBytes mem a k :=
  readBytes_congr fun t ht => by
    rw [writeBytes_apply hb, if_neg]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem readBytes_write_hit {mem : Word → Option Byte} {a n : Nat} {v : Word}
    (ha : a + n ≤ 2 ^ 64) : readBytes (writeBytes mem a v n) a n = some (byteList (byteOf v) 0 n) :=
  readBytes_of fun t ht => by rw [writeBytes_hit ht ha, Nat.zero_add]

theorem writeBytes_out {mem : Word → Option Byte} {b n : Nat} {v x : Word} (hb : b + n ≤ 2 ^ 64)
    (h : ¬ (b ≤ x.toNat ∧ x.toNat < b + n)) : writeBytes mem b v n x = mem x := by
  rw [writeBytes_apply hb, if_neg h]

theorem rd_eq {m : Machine} {a : Nat} (h : readable a 8 = true) (ha : a < 2 ^ 64) :
    rd m a = (readBytes m.mem a 8).map ofBytesLE := by
  unfold rd Machine.load; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, if_pos h]

/-- `rd` reads only the 8 bytes at `a`. -/
theorem rd_congr {m m' : Machine} {a : Nat} (ha : a + 8 < 2 ^ 64)
    (h : ∀ t < 8, m.mem (BitVec.ofNat 64 (a + t)) = m'.mem (BitVec.ofNat 64 (a + t))) :
    rd m a = rd m' a := by
  unfold rd Machine.load
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), readBytes_congr h]

/-! ## The allocator's bytes -/

theorem arena_not_written {a : Word} (h : Arena a) : ¬ Written a := by
  unfold Arena flBase posAddr heapTop at h; unfold Written callSp stackTop bumpAddr; omega

theorem arena_loaded {a : Word} (h : Arena a) : bssLo ≤ a.toNat ∧ a.toNat < heapTop := by
  unfold Arena flBase posAddr heapTop at h; unfold bssLo heapTop; omega

theorem heapVars_all : (List.range 16).all (fun d => heapVars.getD d 0 ==
    if d < 8 then BitVec.ofNat 8 (heapLo >>> (8 * d))
    else BitVec.ofNat 8 (heapTop >>> (8 * (d - 8)))) = true := by decide +kernel

theorem heapVars_eq (d : Nat) (hd : d < 16) : heapVars.getD d 0 =
    if d < 8 then BitVec.ofNat 8 (heapLo >>> (8 * d))
    else BitVec.ofNat 8 (heapTop >>> (8 * (d - 8))) := by
  have := List.all_eq_true.mp heapVars_all d (List.mem_range.mpr hd)
  simpa using this

/-- The loaded bytes are `initM`'s on the allocator's range. -/
theorem rwByte_heapByte (n : Nat) : rwByte n = heapByte heapLo n := by
  unfold rwByte heapByte
  by_cases h : posAddr ≤ n ∧ n < posAddr + 16
  · rw [if_pos h, heapVars_eq _ (by omega)]
    by_cases h8 : n - posAddr < 8
    · rw [if_pos h8, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h8, if_neg (by omega), if_pos ⟨by unfold topAddr posAddr at *; omega,
        by unfold topAddr posAddr at *; omega⟩,
        show n - posAddr - 8 = n - topAddr by unfold topAddr posAddr; omega]
  · rw [if_neg h, if_neg (by omega), if_neg (by unfold topAddr posAddr at *; omega)]

/-- `Init` depends only on the allocator's bytes. -/
theorem init_of_arena {m m' : Machine} (h : ∀ a, Arena a → m.mem a = m'.mem a) (hi : Init m') :
    Init m := by
  have hA : ∀ b, (∀ t < 8, Arena (BitVec.ofNat 64 (b + t))) → b + 8 < 2 ^ 64 → rd m b = rd m' b :=
    fun b hb hl => rd_congr hl fun t ht => h _ (hb t ht)
  refine ⟨fun a ha => by rw [h a ha]; exact hi.present a ha, fun k hk => ?_, ?_, ?_⟩
  · rw [← hi.heads k hk]
    refine hA _ (fun t ht => ?_) (by unfold flBase; omega)
    unfold Arena; left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold flBase; omega)]; omega
  · rw [← hi.pos]
    refine hA _ (fun t ht => ?_) (by unfold posAddr; omega)
    unfold Arena; right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold posAddr; omega)]
    unfold posAddr heapTop; omega
  · rw [← hi.top]
    refine hA _ (fun t ht => ?_) (by unfold topAddr; omega)
    unfold Arena; right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold topAddr; omega)]
    unfold topAddr posAddr heapTop; omega

/-- The allocator's bytes of a machine that agrees with a loaded `m0` outside `Written`. -/
theorem arena_initM {m0 m : Machine} (hl : ElfLoaded m0) (hs : SameOutside Written m0 m) :
    ∀ a, Arena a → m.mem a = initM.mem a := by
  intro a ha
  rw [hs a (arena_not_written ha), hl a (arena_loaded ha).1 (arena_loaded ha).2, rwByte_heapByte]
  rfl

/-- S13's start-up state is the one the chain establishes: at the call of `guestMain` every
allocator byte equals that of `Alloc.initM`, the machine of `alloc_free_alloc`. -/
theorem alloc_initM {m0 m : Machine} (hpre : StartPre m0) (hc : GuestCall m0 m) :
    ∀ a, Arena a → m.mem a = initM.mem a :=
  arena_initM hpre.2.2 hc.same

/-! ## `GuestCall` -/

theorem callM_same (R : Fin 32 → Word) (M : Word → Option Byte) :
    SameOutside Written ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ (callM R M) := by
  intro a h
  unfold Written callSp stackTop bumpAddr at h
  simp only [callM]
  simp (disch := first | decide | omega) only [writeBytes_out]

macro "frame_tac" : tactic => `(tactic| (
  rw [rd_eq (by decide) (by decide)]
  simp only [callM, callSp, bumpAddr, Nat.reduceAdd]
  simp (disch := decide) only [readBytes_write_miss, readBytes_write_hit, Option.map_some,
    ofBytesLE_bytes8]
  try simp [Machine.reg, initArray, zmainRet, startRet, bumpLo, bumpHi]))

macro "reg_tac" : tactic => `(tactic| (
  simp only [Machine.reg, callM, upd_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Fin.val_eq_zero_iff]
  decide))

theorem guest_call (R : Fin 32 → Word) (M : Word → Option Byte)
    (hpre : StartPre ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩) : GuestCall ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ (callM R M) := by
  have hP : Pres M := hpre.2.1
  have hsame := callM_same R M
  have hne : ∀ i k : Fin 32, 18 ≤ i.val → k.val < 18 → (i = k) = False :=
    fun i k hi hk => eq_false fun h => by subst h; omega
  refine ⟨by simp [callM, guestMainEntry], by reg_tac, by reg_tac, by reg_tac, by reg_tac,
    by reg_tac, fun i h1 h2 => ?_, ⟨by frame_tac, by frame_tac⟩,
    ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩, ⟨by frame_tac, by frame_tac⟩, hsame,
    ?_, init_of_arena (arena_initM hpre.2.2 hsame) init_initM⟩
  · simp only [Machine.reg, callM, upd_apply, hne i 1 h1 (by decide), hne i 2 h1 (by decide),
      hne i 3 h1 (by decide), hne i 8 h1 (by decide), hne i 9 h1 (by decide),
      hne i 10 h1 (by decide), hne i 11 h1 (by decide), hne i 12 h1 (by decide),
      hne i 13 h1 (by decide), if_false]
  · exact pres_write (pres_write (pres_write (pres_write (pres_write (pres_write (pres_write
      (pres_write hP)))))))

/-- The chain: from ZisK's start state at the ELF entry point, the machine reaches
`root.guestMain`'s entry within 32 instructions, in the state `GuestCall`. -/
theorem start_call : Spec zesuImage entry 32 StartPre GuestCall := by
  intro m hpc hpre
  obtain ⟨R, pc, M⟩ := m
  have hpc' : pc = (BitVec.ofNat 64 (addr% _start)) := BitVec.eq_of_toNat_eq (by simpa [entry] using hpc)
  subst hpc'
  exact (run R M hpre.2.1).mono (Nat.le_refl _) fun m hm => hm ▸ guest_call R M hpre

/-- The top-level theorem of plan S19, `root.guestMain` its one assumed callee: for any contract
`hG` of `guestMain` whose precondition holds at the call (`hPre`), the program run from ZisK's
start state ends, within `32 + B` instructions, in a state `guestMain`'s `Post` relates to the
call state `GuestCall`. -/
theorem start_spec {Pre : Machine → Prop} {Post : Machine → Machine → Prop} {B : Nat}
    (hG : Spec zesuImage guestMainEntry B Pre Post)
    (hPre : ∀ m0 m, StartPre m0 → GuestCall m0 m → Pre m) :
    Spec zesuImage entry (32 + B) StartPre (fun m0 m' => ∃ m, GuestCall m0 m ∧ Post m m') :=
  fun m0 hpc hpre => (start_call m0 hpc hpre).trans fun m hc =>
    (hG m hc.pc (hPre m0 m hpre hc)).mono (Nat.le_refl _) fun _ hp => ⟨m, hc, hp⟩

end ZesuExec.Fn.Entry
