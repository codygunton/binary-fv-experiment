import ZesuExec.Fn.BaLessThan.Runs
import ZesuExec.Fn.MergeInPlace.Spill
import ZesuExec.Vc.Assemble

/-!
# `computeHash…lessThan` in the obligation framework

`σ` is the entry machine `m`. Bytes `X m j` and `Y m j` (`j < 20`) are the two address fields.

* entry: `mh = m` and `Pre m`.
* byte cut `k` (`BA k`): `Pre m`, `Common` (`sp`, `s0` as the prologue sets them, the saved
  registers in their slots, the frame present, memory changed only in the frame, rodata),
  bytes `0 … k-1` equal, `a0 = 1`, and every byte `j ≥ k` of both fields at its location
  (`xloc j`, `yloc j`: a register, or a frame slot holding the zero-extended byte).
* epilogue: `Pre m`, `Common`, `a0 = res (lexLt …)`.

Budgets: `bound` at the entry, `16 + 10 (20 - k)` at byte cut `k` (at most 9 instructions per byte
to the next cut, 9 to the epilogue cut), `16` at the epilogue (15 instructions to the return).
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (lexLt ovL FrameU64 match_ovL lex_prefix byte_word_eq byte_word_ult
  init1_eval init_entry keeps_of reg_at inW_entry mem_nowrite)

/-! ## The two fields and the locations of their bytes -/

def X (m : Machine) (j : Nat) : Byte := (m.mem (m.reg 10 + w (off + j))).getD 0
def Y (m : Machine) (j : Nat) : Byte := (m.mem (m.reg 11 + w (off + j))).getD 0

/-- A byte as the word `lbu` loads. -/
def zx (b : Byte) : Word := w b.toNat

/-- Where a byte is kept between the loads and its comparison. -/
inductive Loc | reg (r : Nat) | slot (o : Nat)

/-- Byte `0x50 + j` of `a0`'s field. -/
def xloc : Nat → Loc
  | 2 => .reg 29 | 3 => .reg 7 | 4 => .reg 5 | 5 => .reg 16 | 6 => .reg 14 | 7 => .reg 1
  | 8 => .reg 26 | 9 => .reg 24 | 10 => .reg 22 | 11 => .reg 20 | 12 => .reg 18
  | 13 => .slot 0x60 | 14 => .slot 0x58 | 15 => .slot 0x48 | 16 => .slot 0x38
  | 17 => .slot 0x10 | 18 => .slot 0x20 | _ => .slot 0x28

/-- Byte `0x50 + j` of `a1`'s field. -/
def yloc : Nat → Loc
  | 2 => .reg 31 | 3 => .reg 30 | 4 => .reg 28 | 5 => .reg 6 | 6 => .reg 17 | 7 => .reg 15
  | 8 => .reg 13 | 9 => .reg 27 | 10 => .reg 25 | 11 => .reg 23 | 12 => .reg 21 | 13 => .reg 19
  | 14 => .slot 0x50 | 15 => .slot 0x40 | 16 => .slot 0x30 | 17 => .slot 0x00
  | 18 => .slot 0x08 | _ => .slot 0x18

/-- `v` is at location `l` (frame base `f`). -/
def LocIs (f : Word) (mh : Machine) : Loc → Word → Prop
  | .reg r, v => mh.reg (Fin.ofNat 32 r) = v
  | .slot o, v => FrameU64 mh f o v

/-! ## Assertions -/

/-- What every cut after the prologue keeps. -/
def Common (m mh : Machine) : Prop :=
  RodataLoaded zesuImage mh ∧ mh.reg 2 = frame m ∧ mh.reg 8 = m.reg 2 ∧
  (∀ s ∈ saved, FrameU64 mh (frame m) s.1 (m.reg (Fin.ofNat 32 s.2))) ∧
  (∀ j < fs, (mh.mem (frame m + w j)).isSome) ∧ SameOutside (InRange (frame m) fs) m mh

def EntA (m mh : Machine) : Prop := mh = m ∧ mh.pc.toNat = entry ∧ Pre m

/-- Byte cut `k`. -/
def BA (k : Nat) (m mh : Machine) : Prop :=
  Pre m ∧ mh.pc.toNat = pcB k ∧ Common m mh ∧ (∀ j < k, X m j = Y m j) ∧ mh.reg 10 = 1 ∧
  ∀ j, k ≤ j → j < klen →
    LocIs (frame m) mh (xloc j) (zx (X m j)) ∧ LocIs (frame m) mh (yloc j) (zx (Y m j))

/-- The epilogue join: `a0` is the result. -/
def EA (m mh : Machine) : Prop :=
  Pre m ∧ mh.pc.toNat = epi ∧ Common m mh ∧
    mh.reg 10 = res (lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)))

/-! ## The plan -/

def cE : Cut Machine where
  pc := entry
  S := S0
  A := EntA
  env := fun m _ => env0 m
  budget := fun _ _ => bound

def cB (k : Nat) : Cut Machine where
  pc := pcB k
  S := SF
  A := BA k
  env := fun _ mh => envF mh
  budget := fun _ _ => 16 + 10 * (20 - k)

def cEp : Cut Machine where
  pc := epi
  S := SE
  A := EA
  env := fun m mh => envE m mh
  budget := fun _ _ => 16

def vcPlan : Plan Machine zesuImage where
  cuts := [cE, cB 2, cB 3, cB 4, cB 5, cB 6, cB 7, cB 8, cB 9, cB 10, cB 11, cB 12, cB 13, cB 14,
    cB 15, cB 16, cB 17, cB 18, cB 19, cEp]
  fuel := 400
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = pcB 2 then runB2_leaves
    else if pc = pcB 3 then runB3_leaves else if pc = pcB 4 then runB4_leaves
    else if pc = pcB 5 then runB5_leaves else if pc = pcB 6 then runB6_leaves
    else if pc = pcB 7 then runB7_leaves else if pc = pcB 8 then runB8_leaves
    else if pc = pcB 9 then runB9_leaves else if pc = pcB 10 then runB10_leaves
    else if pc = pcB 11 then runB11_leaves else if pc = pcB 12 then runB12_leaves
    else if pc = pcB 13 then runB13_leaves else if pc = pcB 14 then runB14_leaves
    else if pc = pcB 15 then runB15_leaves else if pc = pcB 16 then runB16_leaves
    else if pc = pcB 17 then runB17_leaves else if pc = pcB 18 then runB18_leaves
    else if pc = pcB 19 then runB19_leaves else if pc = epi then runEp_leaves else []
  callee := fun _ => none
  Post := Post

zesu_plan L5392 := vcPlan

end ZesuExec.Fn.BaLessThan
