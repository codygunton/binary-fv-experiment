import ZesuExec.Fn.SortBlock.C9057.IpP3Forms
import ZesuExec.Fn.SortBlock.C9057.PwForms
import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `sort.block.block__anon_9057`: the in-place pair's body up to the merge (S33 segment 1)

Pair `j` of the in-place level (`IpP3Forms.lean`; `A = [ia, pb)`, `B = [pb, pe)`, the items `Gc`
after `j` pairs, `IpPair`), `block.zig` 577–595:

* `B9057+0x4ae8`: the body after `pull[1]`'s check, the registers of `b0` (`ih9F … .b0`);
* `c` at `B9057+0x4b38`: after `lt(items[B.end - 1], items[A.start])` (`a0`);
* `rA` `B9057+0x4bc8`, `rB` `B9057+0x4d88`, `rC` `B9057+0x4f34`: the inlined `mem.rotate` of
  `[A.start, B.end)` by `|A|` (three `mem.reverse` loops, two elements per iteration, as the 2-way
  branch's `rvA`/`rvB`/`rvC`, `PwForms.lean`), then the pair is done (`B9057+0x49bc`);
* `k` at `B9057+0x50a0`: the first comparison false, after `lt(items[A.end], items[A.end - 1])`;
* `tg` at `B9057+0x5118`: the tagging loop (`block.zig` 589–595), `t` swaps of `items[indexA = t]`
  with `items[A.start + f + t·K]` done (`tagG`), start state `STg` (the element `items[index]`
  addressed through `s11`, as segment 2's `SIx`).

The frame slots: the pair loop's (`ip3S`, 232, 216) and the body's: 208 = `B.end` (`ra` saved),
384 = `24·A.start`, from the rotation on 352 = `A.end`, 184 = `B.end`, 328 = `A.start`; in the
tagging loop 376 = `|A|`, 336 = `firstA.end`.

Budgets: the pair's floor (`ihF`'s `done` at `B.end`, slot 208) plus `2^26` per element of the pair
(`2^26·(B.end − A.start)`, room for the merge that follows the tagging loop) and `2^7` per swap of
the reversals, per element of the pair (`k`) or per element from `index` to `A.end` (`tg`) still to do.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs revAt rev)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl)

/-- The pair's start items `Gc` (`IpPair` after `j` pairs), in memory as `Gt Gc`, and a fact `F`
about them. -/
def IpB9 (m mh : Machine) (g D s j : Nat) (Gt : (Nat → Nat → Byte) → Nat → Nat → Byte)
    (F : (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gc, MInv cfg (G0 cfg m) (len m / D) (len m % D) D g G1 ∧
    IpPair cfg (G0 cfg m) (len m / D) (len m % D) D g (iF m D g s) (iB m D g s) j G1 Gc ∧
    SliceIs cfg.E (len m) (ptr m) mh (Gt Gc) ∧ F Gc

inductive Ip9B
  | c | rA | rB | rC | k | tg
  deriving DecidableEq, Repr

/-- `block_size` and `firstA`'s length of pair `j`. -/
abbrev iK9 (m : Machine) (g D s : Nat) : Nat := ipBlk (lS m D g) s
abbrev if9 (m : Machine) (g D j s : Nat) : Nat := (pb m D g j - ia m D g s j) % iK9 m g D s

section
variable (m mh : Machine) (g D j s t : Nat)

/-- The phase's registers (`x`: g, D, j, s, t). -/
def Ip9B.regs : Ip9B → List (Nat × Word) :=
  let a := ia m D g s j; let b := pb m D g j; let e := pe m D g j
  fun
  | .c => [(9, w e), (18, w (24 * e)), (19, w a), (20, ip m a), (22, w b), (27, ptr m)]
  | .rA => [(10, ip m (a + t) + w 11), (11, w (b - a)), (12, ip m (b - 1 - t) + w 12),
      (13, ip m (a + (b - a) / 2) + w 11), (18, w (24 * e))]
  | .rB => [(10, w (e - a)), (11, ip m (e - 1 - t) + w 12), (12, ip m (b + t) + w 11),
      (13, ip m (b + (e - b) / 2) + w 11), (18, w (24 * e))]
  | .rC => [(1, w e), (10, ip m (a + t) + w 11), (11, ip m (a + (e - a) / 2) + w 11),
      (18, ip m (e - 1 - t) + w 12), (27, ptr m)]
  | .k => [(9, w e), (19, w a), (20, ip m a), (22, w b), (27, ptr m)]
  | .tg => [(10, w (if9 m g D j s)), (11, ip m t + w 11), (12, w (a + if9 m g D j s + t * iK9 m g D s)),
      (20, ip m a), (27, ptr m)]

/-- The body's slots. -/
def ip9BS : List (Nat × Word) :=
  ip3S m g D s ++ IpH9.slots m g D j .b0 ++ [(208, w (pe m D g j)), (384, w (24 * ia m D g s j))]

def Ip9B.slots : Ip9B → List (Nat × Word)
  | .c => ip9BS m g D j s
  | .k => ip9BS m g D j s ++ [(352, w (pb m D g j))]
  | .rA | .rB | .rC => ip9BS m g D j s ++ [(352, w (pb m D g j)), (184, w (pe m D g j)),
      (328, w (ia m D g s j))]
  | .tg => ip9BS m g D j s ++ [(352, w (pb m D g j)), (184, w (pe m D g j)),
      (376, w (pb m D g j - ia m D g s j)), (328, w (ia m D g s j)),
      (336, w (ia m D g s j + if9 m g D j s))]

/-- The level and the reversal loops' bounds. -/
def Ip9B.L : Ip9B → Prop
  | .c | .k => IpOk9 m g D s j
  | .rA => IpOk9 m g D s j ∧ 2 * t + 2 ≤ pb m D g j - ia m D g s j
  | .rB => IpOk9 m g D s j ∧ 2 * t + 2 ≤ pe m D g j - pb m D g j
  | .rC => IpOk9 m g D s j ∧ 2 * t + 2 ≤ pe m D g j - ia m D g s j
  | .tg => IpOk9 m g D s j ∧ t < (pb m D g j - ia m D g s j) / iK9 m g D s

/-- The phase's items. -/
def Ip9B.P : Ip9B → Prop :=
  let a := ia m D g s j; let b := pb m D g j; let e := pe m D g j
  fun
  | .c => IpB9 m mh g D s j id fun Gc => mh.reg 10 = AeLessThan.res (ltR Gc (e - 1) a)
  | .rA => IpB9 m mh g D s j (revAt a (b - a) t 0) fun Gc => ltR Gc (e - 1) a = true
  | .rB => IpB9 m mh g D s j (fun G => revAt b (e - b) t 0 (rev a (b - a) G)) fun Gc => ltR Gc (e - 1) a = true
  | .rC => IpB9 m mh g D s j (fun G => revAt a (e - a) t 0 (rev b (e - b) (rev a (b - a) G)))
      fun Gc => ltR Gc (e - 1) a = true
  | .k => IpB9 m mh g D s j id fun Gc =>
      ltR Gc (e - 1) a = false ∧ mh.reg 10 = AeLessThan.res (ltR Gc b (b - 1))
  | .tg => IpB9 m mh g D s j (fun G => tagG G (a + if9 m g D j s) (iK9 m g D s) t) fun Gc =>
      ltR Gc (e - 1) a = false ∧ ltR Gc b (b - 1) = true

end

/-- A cut of the pair's body at phase `ph`. -/
def ip9BF (pc : Nat) (ph : Ip9B) : Form Machine where
  pc := pc
  nv := 5
  regs := fun m x => ph.regs m (x 0) (x 1) (x 2) (x 3) (x 4)
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => ph.L m (x 0) (x 1) (x 2) (x 3) (x 4), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ph.slots m (x 0) (x 1) (x 2) (x 3)), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh (x 0) (x 1) (x 2) (x 3) (x 4), none⟩]

/-- What `ip9BF` says, as a proposition. -/
def Ip9BA (pc : Nat) (ph : Ip9B) (m mh : Machine) : Prop :=
  ∃ g D j s t, Pre cfg m ∧ mh.pc.toNat = pc ∧ Common cfg m mh ∧ LvOk m g D ∧ ph.L m g D j s t ∧
    SlotsAre mh (frame cfg m) (ph.slots m g D j s) ∧ ph.P m mh g D j s t ∧
    RegsAre mh (ph.regs m g D j s t)

theorem ip9BF_iff {pc : Nat} {ph : Ip9B} {m mh : Machine} :
    (ip9BF pc ph).A m mh ↔ Ip9BA pc ph m mh := by
  simp only [Form.A, ip9BF, Exs, Form.body, Facts, Slots, Ip9BA, ← regsAre_iff]
  constructor
  · rintro ⟨hpc, g, D, j, s, t, hr, -, hp, hc, hl, hi, hs, ht, -⟩
    exact ⟨g, D, j, s, t, hp, hpc, hc, hl, hi, hs, ht, hr⟩
  · rintro ⟨g, D, j, s, t, hp, hpc, hc, hl, hi, hs, ht, hr⟩
    exact ⟨hpc, g, D, j, s, t, hr, trivial, hp, hc, hl, hi, hs, ht, trivial⟩

/-! ## Budgets and cuts -/

/-- In the pair's body: the floor at `B.end` (slot 208), `2^26` per element of `[A.start, B.end)`
(slot 384 = `24·A.start`), `2^7` per unit of `wk` and `K`. -/
def bQ9 (wk : Machine → Machine → Nat) (K : Nat) (m mh : Machine) : Nat :=
  bI0 m mh + 2 ^ 27 * (len m - iS 208 m mh) + 2 ^ 26 * (iS 208 m mh - iS 384 m mh / 24) + 2 ^ 21 +
    2 ^ 20 + 2 ^ 7 * wk m mh + K

/-- The pair's elements from slots 208 and 384. -/
def wP (m mh : Machine) : Nat := iS 208 m mh - iS 384 m mh / 24

def c7_70340 : Cut Machine :=
  ⟨addr% B9057 + 0x4ae8, SF cfg, (ih9F addr% B9057 + 0x4ae8 .b0).A, fun m mh => envF cfg m mh, bPb 90⟩
def c7_70390 : Cut Machine :=
  ⟨addr% B9057 + 0x4b38, SF cfg, (ip9BF addr% B9057 + 0x4b38 .c).A, fun m mh => envF cfg m mh,
    bQ9 (fun m mh => 3 * wP m mh) (2 ^ 19 + 2 ^ 18)⟩
def c7_70420 : Cut Machine :=
  ⟨addr% B9057 + 0x4bc8, SSw 12 12 10 11, (ip9BF addr% B9057 + 0x4bc8 .rA).A, fun m mh => envSw 12 12 10 11 m mh,
    bQ9 (wR 13 10 fun m mh => 2 * wP m mh) 300⟩
def c7_705e0 : Cut Machine :=
  ⟨addr% B9057 + 0x4d88, SSw 11 12 12 11, (ip9BF addr% B9057 + 0x4d88 .rB).A, fun m mh => envSw 11 12 12 11 m mh,
    bQ9 (wR 13 12 fun _ mh => (mh.reg 10).toNat) 300⟩
def c7_7078c : Cut Machine :=
  ⟨addr% B9057 + 0x4f34, SSw 18 12 10 11, (ip9BF addr% B9057 + 0x4f34 .rC).A, fun m mh => envSw 18 12 10 11 m mh,
    bQ9 (wR 11 10 fun _ _ => 0) 300⟩
def c7_708f8 : Cut Machine :=
  ⟨addr% B9057 + 0x50a0, SF cfg, (ip9BF addr% B9057 + 0x50a0 .k).A, fun m mh => envF cfg m mh, bQ9 wP (2 ^ 19)⟩

/-- `24·a2` as the run computes it. -/
def tgX : Sym := .bin .sub (.bin .sll (.var 12) (.lit 5)) (.bin .sll (.var 12) (.lit 3))

/-- The tagging loop's start state: region 0 the element `items[index]` (`s11 = items.ptr` is its
base less `24·a2`), region 1 the tag `items[indexA]` at `a1 − 11`, region 2 the frame. -/
def STg : SState :=
  entryState (fun i => if i = 27 then some (.bin .sub (.ptr 0 0) tgX) else if i = 11 then some (.ptr 1 11)
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none)
    [elemW, elemW, frameR cfg] []

def envTg (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 27) + w (24 * (mh.reg (Fin.ofNat 32 12)).toNat), 24),
    (mh.reg (Fin.ofNat 32 11) - w 11, 24), (frame cfg m, cfg.fs)]

/-- The tagging loop (`block.zig` 595): `2^7` per element from `index` to `A.end` (slot 352). -/
def c7_70970 : Cut Machine :=
  ⟨addr% B9057 + 0x5118, STg, (ip9BF addr% B9057 + 0x5118 .tg).A, fun m mh => envTg m mh,
    bQ9 (fun m mh => iS 352 m mh - iR 12 m mh) (2 ^ 18)⟩

/-- A body cut in `SF`. -/
theorem s1_cut {pc : Nat} {ph : Ip9B} {m mh : Machine} (hA : (ip9BF pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, _, hp, hpc, hc, -⟩ := ip9BF_iff.mp hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
