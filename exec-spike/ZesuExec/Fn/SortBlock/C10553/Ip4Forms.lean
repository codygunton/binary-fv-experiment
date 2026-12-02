import ZesuExec.Fn.SortBlock.C10553.QwForms
import ZesuExec.Fn.SortBlock.C10553.Ip4Runs
import ZesuExec.Fn.SortBlock.IpRedist

/-!
# `sort.block.block__anon_10553`: the in-place level's last phase in the assertion form (S28)

After the pair loop of the in-place level (group size `g`, `L = decimal_step = lS ≥ 512`,
`IsSqrt L s`, `bs = ipBuf L s`, `F = ipFind L s`, `E = lv (2g) 1` the first pair's end):

1. `sort.insertion(items[bs..F])` (`B10553+0x5700` … `B10553+0x575c`; skipped when `F - bs < 2`):
   outer head `ih` (`i`), inner head `ij` (`i`, `j`), after `lt(items[bs+j], items[bs+j-1])` `ir`,
   the byte swap of elements `bs+j-1`, `bs+j` `isw` (byte `k`);
2. the `pull` loop (`B10553+0x5784` … `B10553+0x5a64`): `rd0` (before it), `pl` (head, `p` the index),
   `pd` (`pull[p]` done); `pull[0] = {F-1, 0, F, 0, E}` redistributes `[0, F)` into `[F, E)`:
   loop head `rl` (`bS` buffer start, `cnt` its length), `rv` (`items[bS]` copied to the frame value
   at `s0 - 0x210`), `findFirstForward`'s skip loop `fs`/`fr` (`p`, `skip`), its two `binaryFirst`s
   `bn`/`bnr` (`curr`, `size`), the rotation `ro`, its three reversals (`r1o`/`r1i`, `r2s`/`r2o`/
   `r2i`, `r3s`/`r3o`/`r3i`; swap `t`, byte `k`) and `rn` (the step done); `pull[1]` is empty.
3. The right case (`B10553+0x5aac` … `B10553+0x5ccc`) is unreachable: its cuts' assertion is `False`.

A cut's form `ip4F pc ph` has eight logical variables `x 0 = g`, `x 1 = D`, `x 2 = s`, and
`a b c d k` (`x 3` … `x 7`) by phase (see `Ip4.regs`). The items: `IpEnd` (the pair loop's end,
the boundary contract with the pair loop: `IpPair` at `J` pairs, `D ≤ 2·J·g`, and `MInv g G1`),
`InsAt`/`InsIn` (insertion sort), `RdBase`/`RdAt` (redistribution, `Fn/SortBlock/IpRedist.lean`);
at `pd` and `pl 1` the level's end `MInv (2g)`.

Budgets (`bI4 ph`): the level's end `bB` plus `bRd` for the whole redistribution (read off the
`pull` slots `count = F`, `range.end = E`: `2^29·F + 2^11·E + 2^11`), the insertion sort
`2^26` per outer element left and `2^11` per inner step. A redistribution step (`rl`) has
`2^28` per unit of `unique = 2·cnt` (slot 408) and `2^11` per element of `[be, E)`; its search
`2^9` per skip-loop round left (`(E - c) / skip`, at most `2·unique`) and per bit of the binary
search's size; its rotation `2^10` per element pair and `8` per byte of the pair being swapped.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs rev revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

/-! ## Sizes -/

section
variable (m : Machine) (D g s : Nat)

/-- `buffer_size` (`buffer1 = [0, bs)`, `buffer2 = [bs, F)`). -/
abbrev iBs : Nat := ipBuf (lS m D g) s
/-- `find`, the values pulled out. -/
abbrev iF4 : Nat := ipFind (lS m D g) s
/-- `buffer2`'s length. -/
abbrev iN : Nat := iF4 m D g s - iBs m D g s
/-- The first pair's end (`pull[0].range.end`). -/
abbrev iE : Nat := lv (sS m D) (sR m D) D (2 * g) 1

end

/-- The in-place level: `decimal_step ≥ 512`, `s = ⌊√decimal_step⌋`. -/
def Ip4Ok (m : Machine) (g D s : Nat) : Prop := 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s

/-- The frame value `items[bS]` is copied to (`s0 - 0x210`). -/
abbrev vbase (m : Machine) : Word := frame cfg m + w 54272

/-! ## Slots -/

/-- The `pull` array (frame `s0 - 0x468`): `pull[0] = {from F-1, to 0, count F, range [0, E)}`,
`pull[1]` zero. -/
def ip4Pull (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  [(53672, w (iF4 m D g s - 1)), (53680, w 0), (53688, w (iF4 m D g s)), (53696, w 0),
    (53704, w (iE m D g)), (53712, w 0), (53720, w 0), (53728, w 0), (53736, w 0), (53744, w 0)]

/-- The level's slots, `numerator_step`/`decimal_step` (264, 280) and the `pull` array. -/
def ip4Base (m : Machine) (g D s : Nat) : List (Nat × Word) :=
  lvSlots m D ++ [(264, w (lR m D g)), (280, w (lS m D g))] ++ ip4Pull m g D s

/-! ## Items -/

section
variable (m mh : Machine) (D g s : Nat)

/-- The pair loop's end (boundary with the pair loop): `G1` the items at the level's head
(`MInv g`), `Gc` the items after all `J` pairs (`IpPair`). -/
def IpEnd (G1 Gc : Nat → Nat → Byte) : Prop :=
  ∃ J, MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1 ∧
    IpPair cfg (G0 cfg m) (sS m D) (sR m D) D g (iF4 m D g s) (iBs m D g s) J G1 Gc ∧
    0 < J ∧ D ≤ 2 * J * g

/-- The items hold `G`. -/
abbrev ItIs (G : Nat → Nat → Byte) : Prop := SliceIs cfg.E (len m) (ptr m) mh G

/-- The frame value holds row `e` of `G`. -/
abbrev ValIs (G : Nat → Nat → Byte) (e : Nat) : Prop := SliceIs cfg.E 1 (vbase m) mh fun _ o => G e o

/-- After the insertion sort. -/
abbrev RdB (Gs : Nat → Nat → Byte) : Prop :=
  RdBase cfg (G0 cfg m) (sS m D) (sR m D) D g (iF4 m D g s) Gs

/-- The redistribution's state (the buffer left at most the values pulled out). -/
abbrev RdS (Gs Gi : Nat → Nat → Byte) (bS cnt : Nat) : Prop :=
  RdBase cfg (G0 cfg m) (sS m D) (sR m D) D g (iF4 m D g s) Gs ∧
    RdAt cfg (sS m D) (sR m D) D g (iF4 m D g s) Gs Gi bS cnt ∧ cnt ≤ iF4 m D g s

/-- The level's end. -/
abbrev Done (G : Nat → Nat → Byte) : Prop := MInv cfg (G0 cfg m) (sS m D) (sR m D) D (2 * g) G

/-- The search split at `idx`: rows of `[be, idx)` below the value `items[bS]`, rows of
`[idx', E)` not (`idx' ≥ idx`). -/
abbrev Below (Gi : Nat → Nat → Byte) (bS be idx : Nat) : Prop :=
  ∀ e, be ≤ e → e < idx → ltR Gi e bS = true
abbrev NotBelow (Gi : Nat → Nat → Byte) (bS idx : Nat) : Prop :=
  ∀ e, idx ≤ e → e < iE m D g → ltR Gi e bS = false

end

/-! ## Phases -/

inductive Ip4
  | ih | ij | ir | isw
  | rd0 | pd | pl
  | rl | rv | fs | fr | bn | bnr | ro
  | r1o | r1i | r2s | r2o | r2i | r3s | r3o | r3i | rn
  deriving DecidableEq, Repr

/-- The phase's registers. Variables: `ih` `a = i`; `ij`/`ir`/`isw` `a = i`, `b = j` (at `isw`
the `j` of the swap; `s10` is already `j - 1`), `k` the byte; `pd`/`pl` `a = p`; from `rl` on
`a = bS`, `b = cnt` (`be = bS + cnt`), `c` = the skip loop's `p`, the binary search's `curr`,
the rotation's `idx`; `d` = `skip`, `size`, the reversal's swap `t`; `k` the byte. -/
def Ip4.regs (m : Machine) (g D s a b c d k : Nat) : Ip4 → List (Nat × Word) :=
  let bs := iBs m D g s; let n := iN m D g s; let E := iE m D g
  let ins := [(19, w n), (20, w (a - 1)), (21, w a), (22, ip m (bs + a - 1))]
  let rb := [(22, w (a + b)), (23, w a), (24, w c), (25, pm m)]
  let r1 := [(10, w (b / 2)), (11, w (104 * (a + b))), (12, w d), (13, ip m (a + b - 1 - d)),
    (14, ip m (a + d)), (19, ip m a), (21, w b)] ++ rb
  let r2 := [(10, w (104 * c)), (11, ip m (a + b + d)), (12, w (c - a)), (13, w ((c - (a + b)) / 2)),
    (14, w d), (15, ip m (c - 1 - d)), (19, ip m a)] ++ rb
  let r3 := [(10, w (104 * c)), (11, w d), (12, w ((c - a) / 2)), (13, ip m (c - 1 - d)),
    (19, ip m (a + d))] ++ rb
  fun
  | .ih => ins
  | .ij | .ir => ins ++ [(23, w (a - b)), (24, w (104 * (bs + a))), (25, ip m (bs + b - 1)), (26, w b)]
  | .isw => ins ++ [(10, ip m (bs + b)), (11, ptr m + w (104 * (bs + b - 1) + k)), (23, w (a - b)),
      (24, w (104 * (bs + a))), (25, ip m (bs + b - 1)), (26, w (b - 1))]
  | .rd0 => []
  | .pd => [(25, pm m)]
  | .pl => [(10, frame cfg m + w (53672 + 40 * a)), (12, w (1 - a)), (25, pm m)]
  | .rl => [(21, w b), (23, w a), (24, w (a + b))]
  | .rv => [(19, ip m a), (21, w b), (22, w (a + b)), (23, w a)]
  | .fs => [(19, ip m a), (20, w (E - d)), (21, w b), (22, w (a + b)), (23, w a), (24, w c), (25, w d)]
  | .fr => [(19, ip m a), (20, w (E - d)), (21, w b), (22, w (a + b)), (23, w a), (24, w c), (25, w d),
      (26, w (c + d))]
  | .bn => [(19, ip m a), (21, w b), (22, w (a + b)), (23, w a), (24, w c), (25, w d)]
  | .bnr => [(19, ip m a), (20, w (d / 2)), (21, w b), (22, w (a + b)), (23, w a), (24, w c), (25, w d)]
  | .ro => [(19, ip m a), (21, w b), (22, w (a + b)), (23, w a), (24, w c)]
  | .r1o => r1
  | .r1i => r1 ++ [(15, ip m (a + b - d)), (16, ptr m + w (104 * (a + d) + k)),
      (17, ptr m + w (104 * (a + b - 1 - d) + k))]
  | .r2s => [(11, w (104 * (a + b))), (19, ip m a), (21, w b)] ++ rb
  | .r2o => r2
  | .r2i => r2 ++ [(16, ip m (c - d)), (17, ptr m + w (104 * (a + b + d) + k)),
      (5, ptr m + w (104 * (c - 1 - d) + k))]
  | .r3s => [(10, w (104 * c)), (12, w (c - a)), (19, ip m a)] ++ rb
  | .r3o => r3
  | .r3i => r3 ++ [(14, ip m (c - d)), (15, ptr m + w (104 * (a + d) + k)),
      (16, ptr m + w (104 * (c - 1 - d) + k))]
  | .rn => rb

/-- The frame slots: the insertion sort's `104·(bs+1)` (224) and `&items[bs]` (368); the `pull`
loop's flag (392: `1` while `pull[0]` runs), `range.end` (400) and `unique = 2·cnt` (408). -/
def Ip4.slots (m : Machine) (g D s a b : Nat) : Ip4 → List (Nat × Word) :=
  let base := ip4Base m g D s
  fun
  | .ih | .ij | .ir | .isw => base ++ [(224, w (104 * (iBs m D g s + 1))), (368, ip m (iBs m D g s))]
  | .rd0 | .pl => base
  | .pd => base ++ [(392, w (1 - a))]
  | _ => base ++ [(392, w 1), (400, w (iE m D g)), (408, w (2 * b))]

/-- The phase's items and model facts. -/
def Ip4.P (m mh : Machine) (g D s a b c d k : Nat) : Ip4 → Prop :=
  let bs := iBs m D g s; let n := iN m D g s; let E := iE m D g
  let Ins := fun (Gc Gi : Nat → Nat → Byte) (j : Nat) =>
    InsIn cfg.E cfg.key Gc Gi bs n a j
  let RoF := fun (Gs Gi : Nat → Nat → Byte) =>
    RdS m D g s Gs Gi a b ∧ 0 < b ∧ Below Gi a (a + b) c ∧ NotBelow m D g Gi a c ∧
      a + b ≤ c ∧ c ≤ E
  fun
  | .ih => ∃ G1 Gc Gi, IpEnd m D g s G1 Gc ∧ InsAt cfg.E cfg.key Gc Gi bs n a ∧ ItIs m mh Gi ∧
      1 ≤ a ∧ a < n
  | .ij => ∃ G1 Gc Gi, IpEnd m D g s G1 Gc ∧ Ins Gc Gi b ∧ ItIs m mh Gi ∧ 1 ≤ b
  | .ir => ∃ G1 Gc Gi, IpEnd m D g s G1 Gc ∧ Ins Gc Gi b ∧ ItIs m mh Gi ∧ 1 ≤ b ∧
      mh.reg 10 = BaLessThan.res (ltR Gi (bs + b) (bs + b - 1))
  | .isw => ∃ G1 Gc Gi, IpEnd m D g s G1 Gc ∧ Ins Gc Gi b ∧ 1 ≤ b ∧
      ltR Gi (bs + b) (bs + b - 1) = true ∧ ItIs m mh (xchB (bs + b - 1) (bs + b) k Gi) ∧ k < 104
  | .rd0 => ∃ Gs, RdB m D g s Gs ∧ ItIs m mh Gs
  | .pl => (a = 0 ∧ ∃ Gs, RdB m D g s Gs ∧ ItIs m mh Gs) ∨ (a = 1 ∧ ∃ G, Done m D g G ∧ ItIs m mh G)
  | .pd => a ≤ 1 ∧ ∃ G, Done m D g G ∧ ItIs m mh G
  | .rl => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b
  | .rv => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧ ValIs m mh Gi a
  | .fs => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧ ValIs m mh Gi a ∧
      Below Gi a (a + b) c ∧ a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ E
  | .fr => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧ ValIs m mh Gi a ∧
      Below Gi a (a + b) c ∧ a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ E ∧
      mh.reg 10 = BaLessThan.res (ltR Gi (c + d - 1) a)
  | .bn => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧ ValIs m mh Gi a ∧
      Below Gi a (a + b) c ∧ NotBelow m D g Gi a (c + d) ∧ a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ E
  | .bnr => ∃ Gs Gi, RdS m D g s Gs Gi a b ∧ ItIs m mh Gi ∧ 0 < b ∧ ValIs m mh Gi a ∧
      Below Gi a (a + b) c ∧ NotBelow m D g Gi a (c + d) ∧ a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ E ∧
      mh.reg 10 = BaLessThan.res (ltR Gi (c + d / 2) a)
  | .ro => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh Gi
  | .r1o => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (revAt a b d 0 Gi) ∧ 2 * d + 2 ≤ b
  | .r1i => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (revAt a b d k Gi) ∧ 2 * d + 2 ≤ b ∧ k < 104
  | .r2s => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (rev a b Gi)
  | .r2o => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (revAt (a + b) (c - (a + b)) d 0 (rev a b Gi)) ∧
      2 * d + 2 ≤ c - (a + b)
  | .r2i => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (revAt (a + b) (c - (a + b)) d k (rev a b Gi)) ∧
      2 * d + 2 ≤ c - (a + b) ∧ k < 104
  | .r3s => ∃ Gs Gi, RoF Gs Gi ∧ ItIs m mh (rev (a + b) (c - (a + b)) (rev a b Gi))
  | .r3o => ∃ Gs Gi, RoF Gs Gi ∧
      ItIs m mh (revAt a (c - a) d 0 (rev (a + b) (c - (a + b)) (rev a b Gi))) ∧ 2 * d + 2 ≤ c - a
  | .r3i => ∃ Gs Gi, RoF Gs Gi ∧
      ItIs m mh (revAt a (c - a) d k (rev (a + b) (c - (a + b)) (rev a b Gi))) ∧
      2 * d + 2 ≤ c - a ∧ k < 104
  | .rn => ∃ Gs Gi, RdS m D g s Gs Gi (a + (c - (a + b)) + 1) (b - 1) ∧ ItIs m mh Gi ∧ 0 < b ∧
      a + b ≤ c ∧ c ≤ E

/-! ## The form -/

/-- A cut of the in-place level's last phase at phase `ph`. -/
def ip4F (pc : Nat) (ph : Ip4) : Form Machine where
  pc := pc
  nv := 8
  regs := fun m x => pwBase m ++ ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => Ip4Ok m (x 0) (x 1) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3) (x 4)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7), none⟩]

/-- What `ip4F` says, as a proposition. -/
def Ip4A (pc : Nat) (ph : Ip4) (m mh : Machine) : Prop :=
  ∃ g D s a b c d k, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ Ip4Ok m g D s ∧
    SlotsAre mh (frame cfg m) (ph.slots m g D s a b) ∧ ph.P m mh g D s a b c d k ∧
    RegsAre mh (pwBase m) ∧ RegsAre mh (ph.regs m g D s a b c d k)

theorem ip4F_iff {pc : Nat} {ph : Ip4} {m mh : Machine} :
    (ip4F pc ph).A m mh ↔ Ip4A pc ph m mh := by
  simp only [Form.A, ip4F, Exs, Form.body, Facts, Slots, Ip4A, ← regsAre_iff, regsAre_append]
  constructor
  · rintro ⟨hpc, g, D, s, a, b, c, d, k, ⟨hr1, hr2⟩, -, hp, hc, hl, hi, hs, hP, -⟩
    exact ⟨g, D, s, a, b, c, d, k, hp, hpc, hc, hl, hi, hs, hP, hr1, hr2⟩
  · rintro ⟨g, D, s, a, b, c, d, k, hp, hpc, hc, hl, hi, hs, hP, hr1, hr2⟩
    exact ⟨hpc, g, D, s, a, b, c, d, k, ⟨hr1, hr2⟩, trivial, hp, hc, hl, hi, hs, hP, trivial⟩

/-! ## Budgets -/

section
variable (m mh : Machine)

/-- A frame slot as a number. -/
abbrev sl (off : Nat) : Nat := MergeInPlace.u64 mh (frame cfg m) off
/-- A register as a number. -/
abbrev rg (r : Nat) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat

/-- The level's end (`bLe` with `decimal_step` from slot 280). -/
def bB : Nat := 2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20

/-- The whole redistribution: `2^29` per value pulled out (`pull[0].count`), `2^11` per element of
the first pair (`pull[0].range.end`). -/
def bRd : Nat := 2 ^ 29 * sl m mh 53688 + 2 ^ 11 * sl m mh 53704 + 2 ^ 11

/-- A redistribution step's search: the steps after it (`2^28` per unit of `unique` = slot 408),
`2^28` for the step and `2^11` per element of `[be, E)` (`be` in register 22, `E` slot 400). -/
def bSr4 : Nat := bB m mh + 2 ^ 28 * (sl m mh 408 - 2) + 2 ^ 28 + 2 ^ 11 * (sl m mh 400 - rg mh 22)

/-- The rotation: the steps after it and `2^11` per element after `idx` (register 24). -/
def bRt : Nat := bB m mh + 2 ^ 28 * (sl m mh 408 - 2) + 2 ^ 11 * (sl m mh 400 - rg mh 24)

/-- Pairs left in the second and third reversal (`idx - be`, `idx - bS` halved). -/
abbrev h2 : Nat := (rg mh 24 - rg mh 22) / 2
abbrev h3 : Nat := (rg mh 24 - rg mh 23) / 2

/-- The insertion sort: `2^26` per outer element left after `i`, `2^11` per inner step left. -/
abbrev bIs : Nat := bB m mh + bRd m mh + 2 ^ 11 * (2 ^ 15 * (rg mh 19 - 1 - rg mh 21) + rg mh 26)

end

/-- The budget of a phase. -/
def bI4 : Ip4 → Machine → Machine → Nat
  | .ih, m, mh => bB m mh + bRd m mh + 2 ^ 26 * (rg mh 19 - rg mh 21) + 1400
  | .ij, m, mh => bIs m mh + 1700
  | .ir, m, mh => bIs m mh + 1250
  | .isw, m, mh => bIs m mh + 8 * (rg mh 10 - rg mh 11) + 1720
  | .rd0, m, mh => bB m mh + bRd m mh + 500
  | .pl, m, mh => bB m mh + rg mh 12 * (bRd m mh + 300) + 150
  | .pd, m, mh => bB m mh + 300 * sl m mh 392 + 100
  | .rl, m, mh => bB m mh + 2 ^ 28 * sl m mh 408 + 2 ^ 11 * (sl m mh 400 - rg mh 24) + 1000
  | .rv, m, mh => bSr4 m mh + 2 ^ 15 + 2 ^ 10 * sl m mh 408 + 2000
  | .fs, m, mh => bSr4 m mh + 2 ^ 15 + 2 ^ 9 * ((sl m mh 400 - rg mh 24) / rg mh 25) + 1400
  | .fr, m, mh => bSr4 m mh + 2 ^ 15 + 2 ^ 9 * ((sl m mh 400 - rg mh 24) / rg mh 25) + 980
  | .bn, m, mh => bSr4 m mh + 2 ^ 9 * (Nat.log2 (rg mh 25) + 1) + 400
  | .bnr, m, mh => bSr4 m mh + 2 ^ 9 * Nat.log2 (rg mh 25) + 500
  | .ro, m, mh => bRt m mh + 2 ^ 10 * (sl m mh 408 / 2 / 2 + h2 mh + h3 mh) + 1500
  | .r1o, m, mh => bRt m mh + 2 ^ 10 * ((rg mh 10 - rg mh 12) + h2 mh + h3 mh) + 1450
  | .r1i, m, mh => bRt m mh + 2 ^ 10 * ((rg mh 10 - rg mh 12 - 1) + h2 mh + h3 mh) +
      8 * (rg mh 15 - rg mh 17) + 1500
  | .r2s, m, mh => bRt m mh + 2 ^ 10 * (h2 mh + h3 mh) + 1400
  | .r2o, m, mh => bRt m mh + 2 ^ 10 * ((rg mh 13 - rg mh 14) + h3 mh) + 1300
  | .r2i, m, mh => bRt m mh + 2 ^ 10 * ((rg mh 13 - rg mh 14 - 1) + h3 mh) + 8 * (rg mh 16 - rg mh 5) + 1350
  | .r3s, m, mh => bRt m mh + 2 ^ 10 * h3 mh + 1250
  | .r3o, m, mh => bRt m mh + 2 ^ 10 * (rg mh 12 - rg mh 11) + 1150
  | .r3i, m, mh => bRt m mh + 2 ^ 10 * (rg mh 12 - rg mh 11 - 1) + 8 * (rg mh 14 - rg mh 16) + 1200
  | .rn, m, mh => bRt m mh + 1100

/-! ## Cuts -/

/-- The environment of `SPull`: the frame below the `pull` array, `pull[pull_index]` at `a0`. -/
def envPull (m mh : Machine) : Env := entryEnv mh [(frame cfg m, 53672), (mh.reg 10, 40)]

/-- A cut starting in `SF`. -/
def ip4C (pc : Nat) (ph : Ip4) : Cut Machine :=
  ⟨pc, SF cfg, (ip4F pc ph).A, fun m mh => envF cfg m mh, bI4 ph⟩
/-- A reversal's byte loop (`Rotate.SI lo hi`). -/
def ip4CI (pc lo hi : Nat) (ph : Ip4) : Cut Machine :=
  ⟨pc, Rotate.SI lo hi, (ip4F pc ph).A, fun _ mh => Rotate.envI lo hi mh, bI4 ph⟩
/-- Unreachable (the right case: `pull[1]` is empty, `pull[0]` was pulled to the left). -/
def ip4CX (pc : Nat) (S : SState) (env : Machine → Machine → Env) : Cut Machine :=
  ⟨pc, S, fun _ _ => False, env, bB⟩

/-- `B10553+0x5700`, boundary with the pair loop (outer head, `i ≥ 1`). -/
def ci4c5d0 : Cut Machine := ip4C addr% B10553 + 0x5700 .ih
def ci4c5f0 : Cut Machine := ip4C addr% B10553 + 0x5720 .ij
def ci4c610 : Cut Machine := ip4C addr% B10553 + 0x5740 .ir
def ci4c62c : Cut Machine :=
  ⟨addr% B10553 + 0x575c, SWd cfg 11 0 1, (ip4F addr% B10553 + 0x575c .isw).A, fun m mh => envWd cfg 11 0 1 m mh, bI4 .isw⟩
/-- `B10553+0x5784`, boundary with the pair loop (`buffer2` shorter than 2: no insertion sort). -/
def ci4c654 : Cut Machine := ip4C addr% B10553 + 0x5784 .rd0
def ci4c66c : Cut Machine := ip4C addr% B10553 + 0x579c .pd
def ci4c68c : Cut Machine := ⟨addr% B10553 + 0x57bc, SPull, (ip4F addr% B10553 + 0x57bc .pl).A, envPull, bI4 .pl⟩
def ci4c6d8 : Cut Machine := ip4C addr% B10553 + 0x5808 .rn
def ci4c708 : Cut Machine := ip4C addr% B10553 + 0x5838 .rl
def ci4c728 : Cut Machine := ip4C addr% B10553 + 0x5858 .rv
def ci4c76c : Cut Machine := ip4C addr% B10553 + 0x589c .fs
def ci4c790 : Cut Machine := ip4C addr% B10553 + 0x58c0 .fr
def ci4c7c8 : Cut Machine := ip4C addr% B10553 + 0x58f8 .bn
def ci4c7e8 : Cut Machine := ip4C addr% B10553 + 0x5918 .bnr
def ci4c80c : Cut Machine := ip4C addr% B10553 + 0x593c .bn
def ci4c82c : Cut Machine := ip4C addr% B10553 + 0x595c .bnr
def ci4c84c : Cut Machine := ip4C addr% B10553 + 0x597c .ro
def ci4c870 : Cut Machine := ip4C addr% B10553 + 0x59a0 .r1o
def ci4c884 : Cut Machine := ip4CI addr% B10553 + 0x59b4 16 17 .r1i
def ci4c8b0 : Cut Machine := ip4C addr% B10553 + 0x59e0 .r2s
def ci4c8d0 : Cut Machine := ip4C addr% B10553 + 0x5a00 .r2o
def ci4c8e4 : Cut Machine := ip4CI addr% B10553 + 0x5a14 17 5 .r2i
def ci4c910 : Cut Machine := ip4C addr% B10553 + 0x5a40 .r3s
def ci4c920 : Cut Machine := ip4C addr% B10553 + 0x5a50 .r3o
def ci4c934 : Cut Machine := ip4CI addr% B10553 + 0x5a64 15 16 .r3i

/-- unreachable (distinct keys): the right case of the redistribution (`pull[p].from <
pull[p].to`); with distinct keys `pull[0]` is pulled to the left and `pull[1]` is empty. -/
def ci4X (pc : Nat) : Cut Machine := ip4CX pc (SF cfg) fun m mh => envF cfg m mh
/-- unreachable (distinct keys): a right-case reversal byte loop. -/
def ci4XI (pc lo hi : Nat) : Cut Machine := ip4CX pc (Rotate.SI lo hi) fun _ mh => Rotate.envI lo hi mh

end ZesuExec.Fn.SortBlock.C10553
