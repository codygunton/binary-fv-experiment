import ZesuExec.Fn.SortBlock.C9057.IpP3Forms
import ZesuExec.Fn.SortBlock.IpRedist

/-!
# `sort.block.block__anon_9057`: the in-place level's last phase (S33, segment 5)

As `C10553/Ip4Forms.lean` (same phases, same model `Fn/SortBlock/IpRedist.lean`) with this copy's
registers and frame: after the pair loop (`B9057+0x49bc` → `B9057+0x77b8`, `buffer2 = [bs, F)` in
`s1 = &items[bs]`, `s2 = F - bs`):

1. `sort.insertion(items[bs..F])` (block.zig 722; only when `F - bs ≥ 2`, so `s > 512`): outer
   head `ih` (`B9057+0x7804`: `s1 = &items[bs+i-1]`, `s2 = n`, `s4 = i`, `s5 = -i`), inner head `ij`
   (`B9057+0x780c`: `s3 = &items[bs+j-1]`, `s6 = -j`), the comparator's return `ir`
   (`B9057+0x781c`; started in `SIs`: region 0 the two elements at `s3`); the 24-byte swap of
   elements `bs+j-1`, `bs+j` is inline.
2. The `pull` loop (block.zig 724): `rd0` (`B9057+0x7924`, before it), `pl` (`B9057+0x7950`, `a2 =
   &pull[p]`, `a1 = 1 - p`; started in `SPl`), `pd` (`B9057+0x7930`, `pull[p]` done: the flag `1 - p`
   in slot 312). `pull[0] = {F-1, 0, F, 0, E}` redistributes `[0, F)` into `[F, E)`; `pull[1]` is
   empty.
3. A redistribution step: `rl` (`B9057+0x79e0`, the loop head: `a3 = bS`, `s7 = be = bS + cnt`,
   `s10 = cnt`, `s3 = unique = 2cnt`, `s11 = items.ptr`, `a2 = &pull[0]`; started in `SRl`), which
   copies `items[bS]` to frame offset 12944 (`-0xa0(s0)`); `findFirstForward`'s skip loop `fs`
   (`B9057+0x7a50`: `s6 = c`, `s1 = skip`, `s11 = E - skip`, `s8 = E`, `s4 = be`) and its return
   `fr` (`B9057+0x7a70`, `lt(items[c + skip - 1], value)`); `binaryFirst` `bn` (`B9057+0x7a94`,
   `B9057+0x7af8`: `s7 = curr`, `s1 = size`) and its return `bnr` (`B9057+0x7ac4`, `B9057+0x7b28`);
   the rotation `ro` (`B9057+0x7b50`, `s7 = idx`); its three reversals, two elements exchanged per
   iteration (`SSw`): `r1o` (`B9057+0x7bec`), `r2s` (`B9057+0x7d38`), `r2o` (`B9057+0x7de0`),
   `r3s` (`B9057+0x7f2c`), `r3o` (`B9057+0x7f90`); `rn` (`B9057+0x798c`, the step done).

A cut's form `s5F pc ph` has the variables `g`, `D`, `s` and `a b c d` by phase (`S5.regs`):
`ih` `a = i`; `ij`/`ir` `a = i`, `b = j`; `pl`/`pd` `a = p`; from `rl` on `a = bS`, `b = cnt`,
`c` = the skip loop's `c`, `curr`, `idx`; `d` = `skip`, `size`, the reversal's pair `t`.

Budgets (`bS5 ph`): the level's end `bE5` (`bLe 0`), the redistribution `bRd5` (`2^29` per value
pulled out, `2^11` per element of the first pair) and per phase as `C10553/Ip4Forms.lean`'s `bI4`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs rev revAt)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR)

/-! ## Sizes and slots -/

/-- The first pair's end (`pull[0].range.end`). -/
abbrev iE9 (m : Machine) (D g : Nat) : Nat := lv (sS m D) (sR m D) D (2 * g) 1

/-- The slots every phase has: the level's (`i1B`) and the `pull` array. -/
def s5B (m : Machine) (g D s : Nat) : List (Nat × Word) := i1B m g D ++ ipPull m g D s

inductive S5
  | ih | ij | ir | rd0 | pl | pd
  | rl | fs | fr | bn | bnr | ro | r1o | r2s | r2o | r3s | r3o | rn
  deriving DecidableEq, Repr

/-- `&pull[0]`. -/
abbrev pl0 (m : Machine) : Word := frame cfg m + w 12680

section
variable (m : Machine) (g D s a b c d : Nat)

/-- The phase's registers. -/
def S5.regs : S5 → List (Nat × Word) :=
  let bs := iB m D g s; let n := iF m D g s - iB m D g s; let E := iE9 m D g
  let ins := [(9, ip m (bs + a - 1)), (18, w n), (20, w a), (21, w (2 ^ 64 - a)), (27, ptr m)]
  let srch := [(19, w (2 * b)), (20, w (a + b)), (24, w E), (26, w b)]
  fun
  | .ih => ins
  | .ij | .ir => ins ++ [(19, ip m (bs + b - 1)), (22, w (2 ^ 64 - b))]
  | .rd0 | .pd => [(27, ptr m)]
  | .pl => [(11, w (1 - a)), (12, frame cfg m + w (12680 + 40 * a)), (27, ptr m)]
  | .rl => [(12, pl0 m), (13, w a), (19, w (2 * b)), (23, w (a + b)), (26, w b), (27, ptr m)]
  | .fs => srch ++ [(9, w d), (18, pmk m 24), (22, w c), (27, w (E - d))]
  | .fr => srch ++ [(9, w d), (18, pmk m 24), (22, w c), (23, w (c + d)), (27, w (E - d))]
  | .bn => srch ++ [(9, w d), (18, ptr m), (23, w c)]
  | .bnr => srch ++ [(9, w d), (18, ptr m), (22, w (d / 2)), (23, w c)]
  | .ro => [(19, w (2 * b)), (20, w (a + b)), (23, w c), (26, w b)]
  | .r1o => [(12, ip m (a + d) + w 11), (13, ip m (a + b - 1 - d) + w 12),
      (14, ip m (a + b / 2) + w 11), (23, w c), (26, w b)]
  | .r2s => [(23, w c), (26, w b)]
  | .r2o => [(10, ip m (a + b + d) + w 11), (11, ip m (c - 1 - d) + w 12),
      (14, w (c - a)), (15, ip m (a + b + (c - (a + b)) / 2) + w 11), (23, w c)]
  | .r3s => [(14, w (c - a)), (23, w c)]
  | .r3o => [(10, ip m (a + d) + w 11), (11, ip m (c - 1 - d) + w 12),
      (12, ip m (a + (c - a) / 2) + w 11), (23, w c)]
  | .rn => [(23, w c)]

/-- The phase's frame slots beyond `s5B`: the flag `1 - p` (312) and `&pull[p]` (320); in a
step `bS` (376) and `24·bS` (368); from the rotation on `unique` (384), `8·be` (360), `be` (328),
`32·be` (352); from the second reversal on `8·idx` (344), `32·idx` (336). -/
def S5.slots : S5 → List (Nat × Word) :=
  let st := [(312, w 1), (320, pl0 m)]
  let sr := st ++ [(376, w a), (368, w (24 * a))]
  let rt := sr ++ [(384, w (2 * b)), (360, w (8 * (a + b))), (328, w (a + b)), (352, w (32 * (a + b)))]
  let r2 := rt ++ [(344, w (8 * c)), (336, w (32 * c))]
  fun
  | .ih | .ij | .ir | .rd0 | .pl => []
  | .pd => [(312, w (1 - a))]
  | .rl => st
  | .fs | .fr | .bn | .bnr | .ro => sr
  | .r1o | .r2s => rt
  | .r2o | .r3s | .r3o | .rn => r2

end

/-! ## Items -/

section
variable (m mh : Machine) (g D s : Nat)

/-- The pair loop's end: `G1` the level's start items (`MInv g`), `Gc` the items after all `J`
pairs (`IpPair`), `D ≤ 2·J·g`. -/
def IpEnd9 (Gc : Nat → Nat → Byte) : Prop :=
  ∃ J G1, MInv cfg (G0 cfg m) (sS m D) (sR m D) D g G1 ∧
    IpPair cfg (G0 cfg m) (sS m D) (sR m D) D g (iF m D g s) (iB m D g s) J G1 Gc ∧
    0 < J ∧ D ≤ 2 * J * g

/-- The items hold `G`. -/
abbrev ItIs9 (G : Nat → Nat → Byte) : Prop := SliceIs cfg.E (len m) (ptr m) mh G

/-- The frame copy (offset 12944) holds row `e` of `G`. -/
abbrev ValIs9 (G : Nat → Nat → Byte) (e : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w 12944) mh fun _ o => G e o

/-- After the insertion sort. -/
abbrev RdB9 (Gs : Nat → Nat → Byte) : Prop :=
  RdBase cfg (G0 cfg m) (sS m D) (sR m D) D g (iF m D g s) Gs

/-- The redistribution's state. -/
abbrev RdS9 (Gs Gi : Nat → Nat → Byte) (bS cnt : Nat) : Prop :=
  RdB9 m g D s Gs ∧ RdAt cfg (sS m D) (sR m D) D g (iF m D g s) Gs Gi bS cnt ∧ cnt ≤ iF m D g s

/-- The level's end. -/
abbrev Done9 (G : Nat → Nat → Byte) : Prop := MInv cfg (G0 cfg m) (sS m D) (sR m D) D (2 * g) G

/-- The rows of `[be, idx)` below row `bS`. -/
abbrev Below9 (Gi : Nat → Nat → Byte) (bS be idx : Nat) : Prop :=
  ∀ e, be ≤ e → e < idx → ltR Gi e bS = true
/-- The rows of `[idx, E)` not below row `bS`. -/
abbrev NotBelow9 (Gi : Nat → Nat → Byte) (bS idx : Nat) : Prop :=
  ∀ e, idx ≤ e → e < iE9 m D g → ltR Gi e bS = false

end

section
variable (m mh : Machine) (g D s a b c d : Nat)

/-- The phase's items and model facts. -/
def S5.P : S5 → Prop :=
  let bs := iB m D g s; let n := iF m D g s - iB m D g s; let E := iE9 m D g
  let Sr := fun (Gs Gi : Nat → Nat → Byte) =>
    RdS9 m g D s Gs Gi a b ∧ ItIs9 m mh Gi ∧ 0 < b ∧ ValIs9 m mh Gi a ∧ Below9 Gi a (a + b) c ∧
      a + b ≤ c ∧ 1 ≤ d ∧ c + d ≤ E
  let RoF := fun (Gs Gi : Nat → Nat → Byte) =>
    RdS9 m g D s Gs Gi a b ∧ 0 < b ∧ Below9 Gi a (a + b) c ∧ NotBelow9 m g D Gi a c ∧
      a + b ≤ c ∧ c ≤ E
  fun
  | .ih => 512 < s ∧ ∃ Gc Gi, IpEnd9 m g D s Gc ∧ InsAt cfg.E cfg.key Gc Gi bs n a ∧ ItIs9 m mh Gi ∧
      1 ≤ a ∧ a < n
  | .ij => 512 < s ∧ ∃ Gc Gi, IpEnd9 m g D s Gc ∧ InsIn cfg.E cfg.key Gc Gi bs n a b ∧
      ItIs9 m mh Gi ∧ 1 ≤ b
  | .ir => 512 < s ∧ ∃ Gc Gi, IpEnd9 m g D s Gc ∧ InsIn cfg.E cfg.key Gc Gi bs n a b ∧
      ItIs9 m mh Gi ∧ 1 ≤ b ∧ mh.reg 10 = AeLessThan.res (ltR Gi (bs + b) (bs + b - 1))
  | .rd0 => ∃ Gs, RdB9 m g D s Gs ∧ ItIs9 m mh Gs
  | .pl => (a = 0 ∧ ∃ Gs, RdB9 m g D s Gs ∧ ItIs9 m mh Gs) ∨ (a = 1 ∧ ∃ G, Done9 m g D G ∧ ItIs9 m mh G)
  | .pd => a ≤ 1 ∧ ∃ G, Done9 m g D G ∧ ItIs9 m mh G
  | .rl => ∃ Gs Gi, RdS9 m g D s Gs Gi a b ∧ ItIs9 m mh Gi ∧ 0 < b
  | .fs => ∃ Gs Gi, Sr Gs Gi
  | .fr => ∃ Gs Gi, Sr Gs Gi ∧ mh.reg 10 = AeLessThan.res (ltR Gi (c + d - 1) a)
  | .bn => ∃ Gs Gi, Sr Gs Gi ∧ NotBelow9 m g D Gi a (c + d)
  | .bnr => ∃ Gs Gi, Sr Gs Gi ∧ NotBelow9 m g D Gi a (c + d) ∧
      mh.reg 10 = AeLessThan.res (ltR Gi (c + d / 2) a)
  | .ro => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh Gi
  | .r1o => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh (revAt a b d 0 Gi) ∧ 2 * d + 2 ≤ b
  | .r2s => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh (rev a b Gi)
  | .r2o => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh (revAt (a + b) (c - (a + b)) d 0 (rev a b Gi)) ∧
      2 * d + 2 ≤ c - (a + b)
  | .r3s => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh (rev (a + b) (c - (a + b)) (rev a b Gi))
  | .r3o => ∃ Gs Gi, RoF Gs Gi ∧
      ItIs9 m mh (revAt a (c - a) d 0 (rev (a + b) (c - (a + b)) (rev a b Gi))) ∧ 2 * d + 2 ≤ c - a
  | .rn => ∃ Gs Gi, RoF Gs Gi ∧ ItIs9 m mh (rdRot a b c Gi)

end

/-! ## The form -/

/-- The in-place level: `decimal_step ≥ 512`, `s = ⌊√decimal_step⌋`. -/
def S5Ok (m : Machine) (g D s : Nat) : Prop := 512 ≤ lS m D g ∧ IsSqrt (lS m D g) s

/-- A cut of the in-place level's last phase at phase `ph`. -/
def s5F (pc : Nat) (ph : S5) : Form Machine where
  pc := pc
  nv := 7
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => S5Ok m (x 0) (x 1) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m)
      (s5B m (x 0) (x 1) (x 2) ++ ph.slots m (x 3) (x 4) (x 5)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), none⟩]

/-- What `s5F` says, as a proposition. -/
def S5A (pc : Nat) (ph : S5) (m mh : Machine) : Prop :=
  ∃ g D s a b c d, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ S5Ok m g D s ∧
    SlotsAre mh (frame cfg m) (s5B m g D s ++ ph.slots m a b c) ∧ ph.P m mh g D s a b c d ∧
    RegsAre mh (ph.regs m g D s a b c d)

theorem s5F_iff {pc : Nat} {ph : S5} {m mh : Machine} :
    (s5F pc ph).A m mh ↔ S5A pc ph m mh := by
  simp only [Form.A, s5F, Exs, Form.body, Facts, Slots, S5A, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, s, a, b, c, d, hr, -, hp, hc, hl, hi, hs, hP, -⟩
    exact ⟨g, D, s, a, b, c, d, hp, hpc, hc, hl, hi, hs, hP, hr⟩
  · rintro ⟨g, D, s, a, b, c, d, hp, hpc, hc, hl, hi, hs, hP, hr⟩
    exact ⟨hpc, g, D, s, a, b, c, d, hr, trivial, hp, hc, hl, hi, hs, hP, trivial⟩

/-! ## Budgets -/

section
variable (m mh : Machine)

/-- A frame slot as a number. -/
abbrev sl9 (off : Nat) : Nat := MergeInPlace.u64 mh (frame cfg m) off
/-- A register as a number. -/
abbrev rg9 (r : Nat) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
/-- A register holding `-x`, as `x`. -/
abbrev rgN9 (r : Nat) : Nat := ((0 : Word) - mh.reg (Fin.ofNat 32 r)).toNat

/-- The level's end (`bLe 0`). -/
def bE5 : Nat := 2 ^ 56 * (31 - Nat.log2 (slS m mh)) + 2 ^ 20

/-- The whole redistribution: `2^29` per value pulled out (`pull[0].count`, slot 12696), `2^11`
per element of the first pair (`pull[0].range.end`, slot 12712). -/
def bRd5 : Nat := 2 ^ 29 * sl9 m mh 12696 + 2 ^ 11 * sl9 m mh 12712 + 2 ^ 11

/-- A step's search: the steps after it (`2^28` per unit of `unique` in `s3`), `2^28` for the step,
`2^11` per element of `[be, E)` (`be` in `s4`). -/
def bSr5 : Nat := bE5 m mh + 2 ^ 28 * (rg9 mh 19 - 2) + 2 ^ 28 + 2 ^ 11 * (sl9 m mh 12712 - rg9 mh 20)

/-- The rotation: the steps after it (`unique` in `s3` at `ro`, slot 384 after) and `2^11` per
element after `idx` (`s7`). -/
def bRo5 (u : Nat) : Nat := bE5 m mh + 2 ^ 28 * (u - 2) + 2 ^ 11 * (sl9 m mh 12712 - rg9 mh 23)

/-- Pairs left in the second and third reversal. -/
abbrev h2r : Nat := (rg9 mh 23 - sl9 m mh 328) / 2
abbrev h3r : Nat := (rg9 mh 23 - sl9 m mh 376) / 2

/-- The insertion sort: `2^28` per outer element left after `i`, `2^11` per inner step left. -/
abbrev bIs5 : Nat := bE5 m mh + bRd5 m mh + 2 ^ 11 * (2 ^ 17 * (rg9 mh 18 - 1 - rg9 mh 20) + rgN9 mh 22)

end

/-- The budget of a phase. -/
def bS5 : S5 → Machine → Machine → Nat
  | .ih, m, mh => bE5 m mh + bRd5 m mh + 2 ^ 28 * (rg9 mh 18 - rg9 mh 20) + 1400
  | .ij, m, mh => bIs5 m mh + 1700
  | .ir, m, mh => bIs5 m mh + 1250
  | .rd0, m, mh => bE5 m mh + bRd5 m mh + 700
  | .pl, m, mh => bE5 m mh + rg9 mh 11 * (bRd5 m mh + 300) + 250
  | .pd, m, mh => bE5 m mh + 300 * sl9 m mh 312 + 120
  | .rl, m, mh => bE5 m mh + 2 ^ 28 * rg9 mh 19 + 2 ^ 11 * (sl9 m mh 12712 - rg9 mh 23) + 1000
  | .fs, m, mh => bSr5 m mh + 2 ^ 15 + 2 ^ 9 * ((sl9 m mh 12712 - rg9 mh 22) / rg9 mh 9) + 1400
  | .fr, m, mh => bSr5 m mh + 2 ^ 15 + 2 ^ 9 * ((sl9 m mh 12712 - rg9 mh 22) / rg9 mh 9) + 980
  | .bn, m, mh => bSr5 m mh + 2 ^ 9 * (Nat.log2 (rg9 mh 9) + 1) + 400
  | .bnr, m, mh => bSr5 m mh + 2 ^ 9 * Nat.log2 (rg9 mh 9) + 500
  | .ro, m, mh => bRo5 m mh (rg9 mh 19) +
      2 ^ 10 * (rg9 mh 26 / 2 + (rg9 mh 23 - rg9 mh 20) / 2 + (rg9 mh 23 - sl9 m mh 376) / 2) + 1500
  | .r1o, m, mh => bRo5 m mh (sl9 m mh 384) +
      2 ^ 10 * ((rg9 mh 14 - rg9 mh 12) / 24 + h2r m mh + h3r m mh) + 1450
  | .r2s, m, mh => bRo5 m mh (sl9 m mh 384) + 2 ^ 10 * (h2r m mh + h3r m mh) + 1400
  | .r2o, m, mh => bRo5 m mh (sl9 m mh 384) + 2 ^ 10 * ((rg9 mh 15 - rg9 mh 10) / 24 + h3r m mh) + 1300
  | .r3s, m, mh => bRo5 m mh (sl9 m mh 384) + 2 ^ 10 * h3r m mh + 1250
  | .r3o, m, mh => bRo5 m mh (sl9 m mh 384) + 2 ^ 10 * ((rg9 mh 12 - rg9 mh 10) / 24) + 1150
  | .rn, m, mh => bRo5 m mh (sl9 m mh 384) + 1100

/-! ## Start states and cuts -/

/-- The insertion sort's comparator return: region 0 the elements `bs+j-1`, `bs+j` at `s3`
(48 bytes), region 1 the frame. -/
def SIs : SState :=
  entryState (fun i => if i = 19 then some (.ptr 0 0) else if i = 2 then some (.ptr 1 0)
    else if i = 8 then some (.ptr 1 cfg.fs) else none) [⟨some 48, 1, true⟩, frameR cfg] []

def envIs (m mh : Machine) : Env := entryEnv mh [(mh.reg 19, 48), (frame cfg m, cfg.fs)]

/-- A step's head (as `SEj`): region 0 the frame (`a2 = &pull[0]` in it), region 1 the element
`items[bS]` (24 bytes, read only); `s11` known as region 1's base less `24·a3` (`a3 = bS`), so the
address the run computes, `s11 + 24·a3`, folds to region 1. -/
def SRl : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 12 then some (.ptr 0 12680) else if i = 27 then some (.bin .sub (.ptr 1 0) (ix24 13))
    else none) [frameR cfg, elemR] []

def envRl (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs),
    (mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 13)).toNat), 24)]

/-- A cut in `SF`. -/
def s5C (pc : Nat) (ph : S5) : Cut Machine :=
  ⟨pc, SF cfg, (s5F pc ph).A, fun m mh => envF cfg m mh, bS5 ph⟩
/-- A reversal loop (`SSw rX oX rY oY`). -/
def s5W (pc rX oX rY oY : Nat) (ph : S5) : Cut Machine :=
  ⟨pc, SSw rX oX rY oY, (s5F pc ph).A, fun m mh => envSw rX oX rY oY m mh, bS5 ph⟩

def c7305c : Cut Machine := s5C addr% B9057 + 0x7804 .ih
def c73064 : Cut Machine := s5C addr% B9057 + 0x780c .ij
def c73074 : Cut Machine :=
  ⟨addr% B9057 + 0x781c, SIs, (s5F addr% B9057 + 0x781c .ir).A, envIs, bS5 .ir⟩
def c7317c : Cut Machine := s5C addr% B9057 + 0x7924 .rd0
def c73188 : Cut Machine := s5C addr% B9057 + 0x7930 .pd
def c731a8 : Cut Machine :=
  ⟨addr% B9057 + 0x7950, SPl, (s5F addr% B9057 + 0x7950 .pl).A, envPl, bS5 .pl⟩
def c731e4 : Cut Machine := s5C addr% B9057 + 0x798c .rn
def c73238 : Cut Machine :=
  ⟨addr% B9057 + 0x79e0, SRl, (s5F addr% B9057 + 0x79e0 .rl).A, envRl, bS5 .rl⟩
def c732a8 : Cut Machine := s5C addr% B9057 + 0x7a50 .fs
def c732c8 : Cut Machine := s5C addr% B9057 + 0x7a70 .fr
def c732ec : Cut Machine := s5C addr% B9057 + 0x7a94 .bn
def c7331c : Cut Machine := s5C addr% B9057 + 0x7ac4 .bnr
def c73350 : Cut Machine := s5C addr% B9057 + 0x7af8 .bn
def c73380 : Cut Machine := s5C addr% B9057 + 0x7b28 .bnr
def c733a8 : Cut Machine := s5C addr% B9057 + 0x7b50 .ro
def c73444 : Cut Machine := s5W addr% B9057 + 0x7bec 13 12 12 11 .r1o
def c73590 : Cut Machine := s5C addr% B9057 + 0x7d38 .r2s
def c73638 : Cut Machine := s5W addr% B9057 + 0x7de0 11 12 10 11 .r2o
def c73784 : Cut Machine := s5C addr% B9057 + 0x7f2c .r3s
def c737e8 : Cut Machine := s5W addr% B9057 + 0x7f90 11 12 10 11 .r3o

/-- A cut in `SF`: the facts its cut lemma needs. -/
theorem s5_cut {pc : Nat} {ph : S5} {m mh : Machine} (hA : (s5F pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, _, _, hp, hpc, hc, -⟩ := s5F_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
