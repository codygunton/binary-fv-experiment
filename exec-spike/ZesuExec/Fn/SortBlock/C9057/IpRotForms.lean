import ZesuExec.Fn.SortBlock.C9057.IpPlForms

/-!
# `sort.block.block__anon_9057`: the pull loop's rotation (S28, P2)

After count `a` of `pull[0]`'s pull loop (`IpPlForms.lean`, `pq` at `B9057+0x37ac`, `index = F - a - 1`),
the inlined `mem.rotate` of `[index, from)` by `count` (`block.zig` 494) with `from - index - count = 0`:
its first reversal is empty (the exit at `B9057+0x37ac`), the second and the third each reverse
`[F - a, F)` (`revAt` of `Fn/Rotate`, two items exchanged per iteration by the `SSw` loops, as the
2-way branch's rotation, `PwLeaves4.lean`), together the identity; then `B9057+0x362c` (`pd`).

* `rh` at `B9057+0x3c40` (the second reversal's head; `SF`);
* `ro` at `B9057+0x3ccc` (its loop, `t` pairs done; `SSw 15 11 16 23`: `s0`… `a5 = &items[F-1-t] + 11`,
  `a6 = &items[F-a+t] + 23`, `a7` the end);
* `rs` at `B9057+0x3e18` (the third reversal's head; `SF`, `a3 = 8(F-1)`, `a4 = 32(F-1)`);
* `rt` at `B9057+0x3e80` (its loop, `t` pairs done; `SSw 11 11 10 23`).

Every phase keeps `P3.slots .pd` (count `a`, `index`) and the rotation's slots 232 (`from = F - 1`),
160 (`from - index = a`), 168 and 176 (`index << 5`, `index << 3`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

section
variable (m : Machine) (g D s a : Nat)

/-- The rotation's slots at count `a`. -/
def i5S : List (Nat × Word) :=
  P3.slots m g D s a .pd ++ [(232, w (iF m D g s - 1)), (160, w a), (168, w (32 * (iF m D g s - a - 1))),
    (176, w (8 * (iF m D g s - a - 1)))]

end

inductive P5
  | rh | ro | rs | rt
  deriving DecidableEq, Repr

section
variable (m : Machine) (g D s a t : Nat)

def P5.regs : P5 → List (Nat × Word)
  | .rh => []
  | .ro => [(13, w (8 * (iF m D g s - 1))), (14, w (32 * (iF m D g s - 1))),
      (15, ip m (iF m D g s - 1 - t) + w 11), (16, ip m (iF m D g s - a + t) + w 23),
      (17, ip m (iF m D g s - a + a / 2) + w 23)]
  | .rs => [(13, w (8 * (iF m D g s - 1))), (14, w (32 * (iF m D g s - 1)))]
  | .rt => [(10, ip m (iF m D g s - a + t) + w 23), (11, ip m (iF m D g s - 1 - t) + w 11),
      (12, ip m (iF m D g s - a + a / 2) + w 23)]

def P5.L : P5 → Prop
  | .rh | .rs => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s
  | .ro | .rt => 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s ∧ 1 ≤ a ∧ a < iF m D g s ∧ 2 * t + 2 ≤ a

end

section
variable (m mh : Machine) (g D s a t : Nat)

/-- The level's items `Gc` (`MInv g`), in memory as `Gt Gc`. -/
def I5It (Gt : (Nat → Nat → Byte) → Nat → Nat → Byte) : Prop :=
  ∃ Gc, MInv cfg (G0 cfg m) (len m / D) (len m % D) D g Gc ∧ SliceIs cfg.E (len m) (ptr m) mh (Gt Gc)

def P5.P : P5 → Prop
  | .rh => LvItems m mh g D
  | .ro => I5It m mh g D (revAt (iF m D g s - a) a t 0)
  | .rs => I5It m mh g D (revAt (iF m D g s - a) a (a / 2) 0)
  | .rt => I5It m mh g D fun G => revAt (iF m D g s - a) a t 0 (revAt (iF m D g s - a) a (a / 2) 0 G)

end

/-- A cut of the rotation at phase `ph`. -/
def i5F (pc : Nat) (ph : P5) : Form Machine where
  pc := pc
  nv := 5
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3) (x 4), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (i5S m (x 0) (x 1) (x 2) (x 3)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4), none⟩]

/-- What `i5F` says, as a proposition. -/
def I5A (pc : Nat) (ph : P5) (m mh : Machine) : Prop :=
  ∃ g D s a t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧
    ph.L m g D s a t ∧ SlotsAre mh (frame cfg m) (i5S m g D s a) ∧ ph.P m mh g D s a t ∧
    RegsAre mh (ph.regs m g D s a t)

theorem i5F_iff {pc : Nat} {ph : P5} {m mh : Machine} :
    (i5F pc ph).A m mh ↔ I5A pc ph m mh := by
  simp only [Form.A, i5F, Exs, Form.body, Facts, Slots, I5A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, t, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, s, a, t, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, s, a, t, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, s, a, t, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets and cuts -/

/-- The pull loop's part of a rotation's budget: `2^31` per count left (slot 216 the count). -/
def bRb (m mh : Machine) : Nat :=
  bI1 m mh + 2 ^ 47 + 2 ^ 31 * (MergeInPlace.u64 mh (frame cfg m) 184 - MergeInPlace.u64 mh (frame cfg m) 216)
def bRh (m mh : Machine) : Nat := bRb m mh + 2 ^ 27 + 600
/-- The second reversal's loop: `400` per pair left (`(a7 - a6) / 24`). -/
def bRo (m mh : Machine) : Nat :=
  bRb m mh + 2 ^ 26 + 200 + 400 * ((mh.reg (Fin.ofNat 32 17) - mh.reg (Fin.ofNat 32 16)).toNat / 24)
def bRs (m mh : Machine) : Nat := bRb m mh + 2 ^ 25 + 300
/-- The third reversal's loop: `400` per pair left (`(a2 - a0) / 24`). -/
def bRt (m mh : Machine) : Nat :=
  bRb m mh + 2 ^ 24 + 200 + 400 * ((mh.reg (Fin.ofNat 32 12) - mh.reg (Fin.ofNat 32 10)).toNat / 24)

def c5f498 : Cut Machine := ⟨addr% B9057 + 0x3c40, SF cfg, (i5F addr% B9057 + 0x3c40 .rh).A, fun m mh => envF cfg m mh, bRh⟩
def c5f524 : Cut Machine :=
  ⟨addr% B9057 + 0x3ccc, SSw 15 11 16 23, (i5F addr% B9057 + 0x3ccc .ro).A, fun m mh => envSw 15 11 16 23 m mh, bRo⟩
def c5f670 : Cut Machine := ⟨addr% B9057 + 0x3e18, SF cfg, (i5F addr% B9057 + 0x3e18 .rs).A, fun m mh => envF cfg m mh, bRs⟩
def c5f6d8 : Cut Machine :=
  ⟨addr% B9057 + 0x3e80, SSw 11 11 10 23, (i5F addr% B9057 + 0x3e80 .rt).A, fun m mh => envSw 11 11 10 23 m mh, bRt⟩

/-- A rotation head in `SF`. -/
theorem i5_cut {pc : Nat} {ph : P5} {m mh : Machine} (hA : (i5F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, hp, hpc, hc, -⟩ := i5F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
