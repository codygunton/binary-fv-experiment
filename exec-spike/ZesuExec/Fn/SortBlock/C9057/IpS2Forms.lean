import ZesuExec.Fn.SortBlock.C9057.IpP3Forms
import ZesuExec.Fn.SortBlock.C9057.IpStates
import ZesuExec.Fn.SortBlock.C9057.QwForms
import ZesuExec.Fn.SortBlock.IpRoll

/-!
# `sort.block.block__anon_9057`: the pair's tagging end and rolling loop (S33 segment 2)

The pair body after the tagging loop (`block.zig` 608–632), as `C10553/Ip3Items.lean` and
`C10553/Ip3FormsB.lean` (phases `b020`, `b048`, `b07c`, `b0c8`, `b258`, `b33c`, `b380`, `b3a0`,
`b3c0`, `b410`), re-derived for 9057's registers and frame (24-byte elements, `cfg.fs = 0x3330`).
Sixteen logical variables, as there: `x 0 = g`, `x 1 = D`, `x 2 = j`, `x 3 = s`, the rolling
state `x 4 = lr` (B elements rolled), `x 5 = lbl` (`lastB`'s length), `x 6 = blockA.end`,
`x 7 = blockB.start`, `x 8 = blockB.end`, `x 9 = indexA` (A blocks dropped; `buffer1.start = 0`),
the phase's own from `x 10`.

The phases (`S2`), by cut point:

* `b0c` (`B9057+0x52b4`): tagging done (`G = tagG Gp (a + f) K n`); `a0 = f`,
  `s3 = min(K, B.length)`, `s4 = &items[A.start]`;
* `b38` (`B9057+0x52e0`, after `memcpy` of `firstA` into the cache) and `ce8` (`B9057+0x5490`, both
  arms joined): the rolling state before the loop (`lr = lbl = 0`, `blockA.end = A.end`,
  `blockB = [A.end, A.end + min(K, B.length))`, `ix = 0`); `ra = blockA.start` at `ce8`;
* `b98` (`B9057+0x5340`): `blockSwap(lastA.start, buffer2.start, f)` after `x 10` elements
  (`a0` left, `a1 = &items[buffer2.start + x 10] + 11`, `s5 = &items[A.start + x 10] + 11`);
* `d90` (`B9057+0x5538`, `blockB` in `a1`/`s3`) and `e50` (`B9057+0x55f8`, `blockB` in slots
  264/272, `&items[blockB.start]` in slot 24): the rolling loop's head (`ra = blockA.start`,
  `a3 = indexA`, `a5 = lastA.end`, `s4`/`s10 = lastB`, `s7 = K`, `s8 = blockA.end`);
* `dc8` (`B9057+0x5570`): a drop finished (slots 320 = old `blockA.start`, 336 = new, 376 =
  `B_remaining` = `lr = lbl`, 296 = `indexA − 1`), registers dead;
* `ebc` (`B9057+0x5664`): `lessThan(items[lastB.end − 1], items[indexA])` returned;
* `f10` (`B9057+0x56b8`): the drop taken, `items[indexA]` copied to the frame (12856), `s6 =
  lastB.start`; `f18` (`B9057+0x56c0`, `binaryFirst`'s loop: `s6 = curr`, `s1 = size`), `f48`
  (`B9057+0x56f0`, its comparator returned);
* `f68` (`B9057+0x5710`): `B_split` in `s6`, the `minA` scan starting (`s9 = blockA.start`);
* `f84` (`B9057+0x572c`): the scan done (`s1 = minA`, `MinTag` over all remaining blocks; slot
  336 = `blockA.start + K`).

`B9057+0x578c` (the drop's `blockSwap(blockA.start, minA, K)` loop) has no form here: its exit
reads `items[blockA.start]` through `ra` reloaded from slot 384 while the loop's own element is
`&items[blockA.start] + 24·a0`, which one start state of the executor cannot both address (an
alternative cut per `a0 = 0` / `minA = blockA.start` would be needed).
-/

namespace ZesuExec.Fn.SortBlock.C9057.S2
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pnn pfl)

/-! ## The pair and its rolling state -/

section
variable (m mh : Machine) (x : Vars)

/-- Pair `j` of the variables as an `RPar` (`A = [ia, pb)`, `B = [pb, pe)`, `block_size`,
`buffer2`). -/
abbrev s2P : RPar :=
  ⟨ia m (x 1) (x 0) (x 3) (x 2), pb m (x 1) (x 0) (x 2), pe m (x 1) (x 0) (x 2),
    ipBlk (lS m (x 1) (x 0)) (x 3), b2s m (x 0) (x 1) (x 3), b2e m (x 0) (x 1) (x 3)⟩

abbrev ya : Nat := (s2P m x).a
abbrev ymA : Nat := (s2P m x).mA
abbrev ye : Nat := (s2P m x).e
abbrev yK : Nat := (s2P m x).K
abbrev yf : Nat := (s2P m x).f
abbrev yn : Nat := (s2P m x).n
abbrev yb2s : Nat := (s2P m x).b2s
/-- `lastA.start`, `lastA`'s length, `blockA.start`. -/
abbrev yla : Nat := (s2P m x).la (x 4) (x 6) (x 9)
abbrev yll : Nat := (s2P m x).ll (x 9)
abbrev ybs : Nat := (s2P m x).bs (x 4) (x 6) (x 9)
/-- `lastB.start`/`lastB.end` as the registers hold them (`0` before the first roll or drop). -/
abbrev ylb0 : Nat := if x 9 = 0 ∧ x 4 = 0 then 0 else ybs m x - x 5
abbrev ylb1 : Nat := if x 9 = 0 ∧ x 4 = 0 then 0 else ybs m x

/-- The pair's start: the level's start items `G1`, the pair loop's invariant on `Gp`, the pair's
facts. -/
def S2Ctx (G1 Gp : Nat → Nat → Byte) : Prop :=
  MInv cfg (G0 cfg m) (len m / x 1) (len m % x 1) (x 1) (x 0) G1 ∧
  IpPair cfg (G0 cfg m) (len m / x 1) (len m % x 1) (x 1) (x 0) (iF m (x 1) (x 0) (x 3))
    (iB m (x 1) (x 0) (x 3)) (x 2) G1 Gp ∧
  PairOk cfg.E cfg.key Gp G1 (s2P m x)

/-- `lt` on rows of `G`. -/
abbrev lt2 (G : Nat → Nat → Byte) (p q : Nat) : Bool := ltBy cfg.key (row cfg.E G p) (row cfg.E G q)

/-- The frame's temporary element (`s0 − 0xf8`, frame `+12856`) holds row `p` of `G`. -/
abbrev Tmp2 (G : Nat → Nat → Byte) (p : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w 12856) mh (fun _ o => G p o)

/-- The merge is needed: `lt(B.last, A.first)` false, `lt(B.first, A.last)` true. -/
abbrev Need2 (Gp : Nat → Nat → Byte) : Prop :=
  lt2 Gp (ye m x - 1) (ya m x) = false ∧ lt2 Gp (ymA m x) (ymA m x - 1) = true

/-- The tagging loop's items: the current items `G` (`F` relates them to `Gp`). -/
def S2Tag (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp G, S2Ctx m x G1 Gp ∧ SliceIs cfg.E (len m) (ptr m) mh G ∧ Need2 m x Gp ∧ F Gp G

/-- The rolling state over `Gp`, `G1`, the cache and the current items, with one more fact. -/
def S2Roll (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Ch G, S2Ctx m x G1 Gp ∧ SliceIs cfg.E (len m) (ptr m) mh G ∧ CacheIs m mh Ch ∧
    RollInv cfg.E cfg.key Gp G1 (s2P m x) Ch G (x 4) (x 5) (x 6) (x 9) ∧
    BlkB (s2P m x) (x 6) (x 7) (x 8) ∧ x 8 ≤ (s2P m x).e ∧ F Gp Ch G

/-- Inside a drop: `Gr`, `Chr` the items and cache before it (`DropPre`), `bsp = x 10` the split,
`mn = x 11` the minimum block's slot (`MinTag` over all remaining blocks), the current items `G`
and cache `Ch` (`F` relates them). -/
def S2Drop (F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop) : Prop :=
  ∃ G1 Gp Chr Gr Ch G, S2Ctx m x G1 Gp ∧ SliceIs cfg.E (len m) (ptr m) mh G ∧ CacheIs m mh Ch ∧
    DropPre cfg.E cfg.key Gp G1 (s2P m x) Chr Gr (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
    Split cfg.E cfg.key (s2P m x) Gr (x 4) (x 5) (x 6) (x 9) (x 10) ∧
    MinTag cfg.E cfg.key (s2P m x) Gr (ybs m x) ((s2P m x).n - x 9) (x 11) ∧ F Gp Chr Gr Ch G

end

/-! ## Phases -/

inductive S2
  | b0c | b38 | b98 | ce8 | d90 | dc8 | e50 | ebc | f10 | f18 | f48 | f68 | f84 | d0 | d1 | d2 | d3
  deriving DecidableEq, Repr

/-- The phase's cut point. -/
def S2.pc : S2 → Nat
  | .b0c => addr% B9057 + 0x52b4
  | .b38 => addr% B9057 + 0x52e0
  | .b98 => addr% B9057 + 0x5340
  | .ce8 => addr% B9057 + 0x5490
  | .d90 => addr% B9057 + 0x5538
  | .dc8 => addr% B9057 + 0x5570
  | .e50 => addr% B9057 + 0x55f8
  | .ebc => addr% B9057 + 0x5664
  | .f10 => addr% B9057 + 0x56b8
  | .f18 => addr% B9057 + 0x56c0
  | .f48 => addr% B9057 + 0x56f0
  | .f68 => addr% B9057 + 0x5710
  | .f84 => addr% B9057 + 0x572c
  | .d0 | .d1 | .d2 | .d3 => addr% B9057 + 0x578c

section
variable (m : Machine) (x : Vars)

/-- `min(block_size, B.length)`. -/
abbrev ybl : Nat := min (yK m x) (ye m x - ymA m x)

/-- The rolling registers of `blockA.start`, `lastB`, `K`, `blockA.end`, `items.ptr` (with `s2`/`s3`
= `8·`/`32·blockA.start`, `s9 = blockA.start` once the loop's head stored them). -/
def s2RollR : List (Nat × Word) :=
  [(18, w (8 * ybs m x)), (19, w (32 * ybs m x)), (23, w (yK m x)), (24, w (x 6)), (25, w (ybs m x)),
    (26, w (ylb1 m x)), (27, ptr m)]

/-- The phase's registers. -/
def S2.regs : S2 → List (Nat × Word)
  | .b0c => [(10, w (yf m x)), (19, w (ybl m x)), (20, ip m (ya m x))]
  | .b38 => [(19, w (ybl m x))]
  | .b98 => [(1, w (ya m x + yf m x)), (10, w (yf m x - x 10)), (11, ip m (yb2s m x + x 10) + w 11),
      (19, w (ybl m x)), (21, ip m (ya m x + x 10) + w 11)]
  | .ce8 => [(1, w (ya m x + yf m x)), (19, w (ybl m x))]
  | .d90 => [(1, w (ybs m x)), (11, w (x 7)), (12, pmk m 24), (13, w (x 9)), (15, w (yla m x + yll m x)),
      (19, w (x 8)), (20, w (ylb0 m x)), (23, w (yK m x)), (24, w (x 6)), (26, w (ylb1 m x)), (27, ptr m)]
  | .dc8 => []
  | .e50 => [(1, w (ybs m x)), (12, pmk m 24), (13, w (x 9)), (15, w (yla m x + yll m x)),
      (20, w (ylb0 m x)), (23, w (yK m x)), (24, w (x 6)), (26, w (ylb1 m x)), (27, ptr m)]
  | .ebc => [(9, w (x 5)), (20, w (ylb0 m x)), (21, w (8 * x 9)), (22, w (32 * x 9))] ++ s2RollR m x
  | .f10 => [(9, w (x 5)), (20, w (ylb0 m x)), (21, ip m (x 9)), (22, w (ylb0 m x))] ++ s2RollR m x
  | .f18 => [(9, w (x 11)), (21, ip m (x 9)), (22, w (x 10))] ++ s2RollR m x
  | .f48 => [(9, w (x 11)), (20, w (x 11 / 2)), (21, ip m (x 9)), (22, w (x 10))] ++ s2RollR m x
  | .f68 => [(21, ip m (x 9)), (22, w (x 10))] ++ s2RollR m x
  | .f84 => [(9, w (x 11)), (18, w (8 * ybs m x)), (19, w (32 * ybs m x)), (21, ip m (x 9)),
      (22, w (x 10)), (23, w (yK m x)), (26, w (ylb1 m x)), (27, ptr m)]
  | .d0 | .d1 | .d2 | .d3 => [(1, ip m (ybs m x)), (10, w (x 12)), (11, ip m (x 11 + x 12) + w 11),
      (12, w (yK m x - x 12)), (21, ip m (x 9))]

/-- The pair body's frame slots: the pair loop's (`ip3S`, the iterator's 232/216) and `B.end`
(184, 208). -/
def s2Base : List (Nat × Word) :=
  ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++
    [(184, w (ye m x)), (208, w (ye m x))]

/-- Before the loop: `A.start` (328), `A.end` (352), `A.length` (376). -/
def s2Pre : List (Nat × Word) := [(328, w (ya m x)), (352, w (ymA m x)), (376, w (ymA m x - ya m x))]

/-- In the loop: `B.end − K` (8), `&items[blockB.start]` (24), `blockB` (264, 272). -/
def s2Loop : List (Nat × Word) := [(8, w (ye m x - yK m x)), (24, ip m (x 7)), (264, w (x 7)), (272, w (x 8))]

/-- The loop body's stores at the head: `indexA` (296), `lastA.end` (304), `blockA.start` (320),
`lastA.start` (328), `blockA.end` (352). -/
def s2Head : List (Nat × Word) :=
  [(296, w (x 9)), (304, w (yla m x + yll m x)), (320, w (ybs m x)), (328, w (yla m x)), (352, w (x 6))]

/-- The phase's frame slots beyond `s2Base`. -/
def S2.slots : S2 → List (Nat × Word)
  | .b0c => s2Pre m x ++ [(336, w (ya m x + yf m x)), (384, w (24 * ya m x))]
  | .b38 => s2Pre m x ++ [(336, w (ya m x + yf m x))]
  | .b98 | .ce8 => s2Pre m x
  | .d90 => [(8, w (ye m x - yK m x)), (328, w (yla m x))]
  | .e50 => s2Loop m x ++ [(328, w (yla m x))]
  | .dc8 => s2Loop m x ++
      [(296, w (x 9 - 1)), (320, w (ybs m x - yK m x)), (336, w (ybs m x)), (352, w (x 6)), (376, w (x 4))]
  | .ebc | .f10 | .f18 | .f48 | .f68 => s2Loop m x ++ s2Head m x
  | .f84 => s2Loop m x ++ s2Head m x ++ [(336, w (ybs m x + yK m x))]
  | .d0 | .d1 | .d2 | .d3 => s2Loop m x ++ s2Head m x ++
      [(288, w (ylb1 m x)), (336, w (ybs m x + yK m x)), (344, w (x 10)), (376, w (ybs m x - x 10)),
        (384, ip m (ybs m x))]

end

/-- The phase's items. -/
def S2.P (m mh : Machine) (x : Vars) : S2 → Prop
  | .b0c => S2Tag m mh x (fun Gp G => G = tagG Gp (ya m x + yf m x) (yK m x) (yn m x))
  | .b38 | .ce8 => S2Roll m mh x (fun _ _ _ => True) ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = ymA m x ∧
      x 7 = ymA m x ∧ x 8 = min (ymA m x + yK m x) (ye m x) ∧ x 9 = 0
  | .b98 => S2Tag m mh x (fun Gp G => G = bswapG (tagG Gp (ya m x + yf m x) (yK m x) (yn m x))
      (ya m x) (yb2s m x) (x 10) ∧ x 10 < yf m x ∧ 512 < yf m x ∧ yb2s m x < (s2P m x).b2e)
  | .d90 | .e50 => S2Roll m mh x (fun _ _ _ => x 9 < yn m x)
  | .dc8 => S2Roll m mh x (fun _ _ _ => 0 < x 9 ∧ x 5 = x 4)
  | .ebc => S2Roll m mh x (fun _ _ G => x 9 < yn m x ∧ 0 < x 5 ∧
      mh.reg 10 = AeLessThan.res (lt2 G (ybs m x - 1) (x 9)))
  | .f10 => S2Roll m mh x (fun _ _ G => x 9 < yn m x ∧
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ Tmp2 m mh G (x 9))
  | .f18 => S2Roll m mh x (fun _ _ G => x 9 < yn m x ∧
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ Tmp2 m mh G (x 9) ∧
      Search cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 10) (x 11) ∧ 0 < x 11)
  | .f48 => S2Roll m mh x (fun _ _ G => x 9 < yn m x ∧
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧ Tmp2 m mh G (x 9) ∧
      Search cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 10) (x 11) ∧ 0 < x 11 ∧
      mh.reg 10 = AeLessThan.res (lt2 G (x 10 + x 11 / 2) (x 9)))
  | .f68 => S2Roll m mh x (fun _ _ G => x 9 < yn m x ∧
      DropCond cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) ∧
      Split cfg.E cfg.key (s2P m x) G (x 4) (x 5) (x 6) (x 9) (x 10))
  | .f84 => S2Drop m mh x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr)
  | .d0 => S2Drop m mh x (fun _ Chr Gr Ch G => G = bswapG Gr (ybs m x) (x 11) (x 12) ∧ x 12 < yK m x ∧
      Ch = Chr ∧ x 12 = 0 ∧ x 11 ≠ ybs m x)
  | .d1 => S2Drop m mh x (fun _ Chr Gr Ch G => G = bswapG Gr (ybs m x) (x 11) (x 12) ∧ x 12 < yK m x ∧
      Ch = Chr ∧ 0 < x 12 ∧ x 11 ≠ ybs m x)
  | .d2 => S2Drop m mh x (fun _ Chr Gr Ch G => G = bswapG Gr (ybs m x) (x 11) (x 12) ∧ x 12 < yK m x ∧
      Ch = Chr ∧ x 12 = 0 ∧ x 11 = ybs m x)
  | .d3 => S2Drop m mh x (fun _ Chr Gr Ch G => G = bswapG Gr (ybs m x) (x 11) (x 12) ∧ x 12 < yK m x ∧
      Ch = Chr ∧ 0 < x 12 ∧ x 11 = ybs m x)

/-! ## The form -/

/-- `blockB.end ≤ B.end` inside a drop (`S2Roll` states it; `BlkB` alone leaves `x 8` free when
`blockB` is empty), for the rolling head `B9057+0x5570` after the drop (DECISIONS S33-21). -/
def S2.B8 (m : Machine) (x : Vars) : S2 → Prop
  | .f84 | .d0 | .d1 | .d2 | .d3 => x 8 ≤ ye m x
  | _ => True

/-- A cut of segment 2 at phase `ph`. -/
def s2F (ph : S2) : Form Machine where
  pc := ph.pc
  nv := 16
  regs := fun m x => ph.regs m x
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk9 m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (s2Base m x ++ ph.slots m x), none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh x, none⟩,
    ⟨.lin, "blockB", fun m x _ => ph.B8 m x, none⟩]

/-- What `s2F` says, as a proposition over the 16 variables. -/
def S2A (ph : S2) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧ SlotsAre mh (frame cfg m) (s2Base m x ++ ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x)

/-- `S2A` with `S2.B8`. -/
def S2A8 (ph : S2) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧ SlotsAre mh (frame cfg m) (s2Base m x ++ ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x) ∧ ph.B8 m x

theorem s2exs_elim {n : Nat} {P : Vars → Prop} : ∀ {Q : Prop}, (∀ x, P x → Q) → Exs n P → Q := by
  induction n generalizing P with
  | zero => intro Q h hx; exact h _ hx
  | succ n ih => intro Q h ⟨a, hx⟩; exact ih (fun x hx' => h _ hx') hx

theorem s2F_A8 {ph : S2} {m mh : Machine} (h : (s2F ph).A m mh) : S2A8 ph m mh := by
  obtain ⟨hpc, hx⟩ := h
  refine s2exs_elim (fun x hb => ?_) hx
  simp only [Form.body, s2F, Facts, Slots] at hb
  obtain ⟨hr, -, hp, hc, hl, hi, hs, ht, h8, -⟩ := hb
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, regsAre_iff.mpr hr, h8⟩

theorem s2F_A {ph : S2} {m mh : Machine} (h : (s2F ph).A m mh) : S2A ph m mh := by
  obtain ⟨x, hp, hpc, hc, hl, hi, hs, ht, hr, -⟩ := s2F_A8 h
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, hr⟩

/-- `Exs n P` from a witness whose variables from `n` on are `0`. -/
theorem s2exs_intro : ∀ {n : Nat} {P : Vars → Prop} (x : Vars), (∀ j, n ≤ j → x j = 0) → P x → Exs n P
  | 0, P, x, h0, hx => by
    have : x = fun _ => 0 := funext fun j => h0 j (Nat.zero_le j)
    subst this; exact hx
  | n + 1, P, x, h0, hx => by
    refine ⟨x 0, s2exs_intro (fun j => x (j + 1)) (fun j hj => h0 (j + 1) (by omega)) ?_⟩
    have : Vars.cons (x 0) (fun j => x (j + 1)) = x := funext fun j => by cases j <;> rfl
    rw [this]; exact hx

/-- The first 16 variables of `x`, the rest `0`. -/
def s2vars (x : Vars) : Vars := fun j => if j < 16 then x j else 0

theorem s2vars_tail (x : Vars) : ∀ j, 16 ≤ j → s2vars x j = 0 := fun j hj => by
  simp only [s2vars]; rw [if_neg (by omega)]

/-- The converse of `s2F_A8` at a witness that vanishes from `16` on (use `s2vars`); `h8` is
`trivial` outside the drop. -/
theorem s2F_of {ph : S2} {m mh : Machine} (x : Vars) (hx : ∀ j, 16 ≤ j → x j = 0)
    (hp : Pre cfg m) (hpc : mh.pc.toNat = ph.pc) (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1))
    (hi : IpOk9 m (x 0) (x 1) (x 3) (x 2))
    (hs : SlotsAre mh (frame cfg m) (s2Base m x ++ ph.slots m x))
    (hP : ph.P m mh x) (hR : RegsAre mh (ph.regs m x)) (h8 : ph.B8 m x := by exact trivial) :
    (s2F ph).A m mh := by
  refine ⟨hpc, s2exs_intro x hx ?_⟩
  simp only [Form.body, s2F, Facts, Slots]
  exact ⟨regsAre_iff.mp hR, trivial, hp, hc, hl, hi, hs, hP, h8, trivial⟩

/-! ## Budgets -/

/-- Register `r`, frame slot `o` as numbers. -/
def rN2 (r : Nat) (mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def sN2 (o : Nat) (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) o

/-- The pair's floor: `c6_70214`'s budget (`bPq 64`) at `B.end = eN`. -/
def bF2 (eN : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 27 * (len m - eN) + 2 ^ 21 + 64

/-- The rolling potential (as `C10553.psi`): `lastA.start = la`, `blockA.start = bs`, `u` (the
uneven rotation still possible: `blockB` nonempty), `lastB`'s length. -/
def psi2 (e la bs : Nat) (u : Bool) (lbl : Nat) : Nat :=
  2 ^ 14 * (e - la) + 2 ^ 14 * (e - bs) + (if u then 2 ^ 14 * (e - bs) else 0) + 2 ^ 9 * lbl + 2 ^ 22

/-- The drop's budget once `B_split = bsp` is known (`blockA.start = bs`): the rolling potential
after the drop, the merge (`2^11` per element of `[la, bsp)`), the block swap, swap and copy
(`3·2^11·K`), `2^13`. -/
def bD2 (e la bs bsp K : Nat) (u : Bool) : Nat :=
  (psi2 e bsp (bs + K) u (bs - bsp) + 1100) + 2 ^ 11 * (bsp - la) + 3 * 2 ^ 11 * K + 2 ^ 13

/-- The drop's `blockSwap` loop: as `bD2` with `2^11` per element left to swap (`a2 = r`) instead
of `2^11·K`, less `128`. -/
def bE2 (e la bs bsp K : Nat) (u : Bool) (r : Nat) : Nat :=
  (psi2 e bsp (bs + K) u (bs - bsp) + 1100) + 2 ^ 11 * (bsp - la) + 2 * 2 ^ 11 * K + 2 ^ 13 +
    2 ^ 11 * r + 128

/-- The phase's budget. -/
def S2.bud (m mh : Machine) : S2 → Nat
  | .b0c => bF2 (sN2 184 m mh) m mh + 2 ^ 16 * (sN2 184 m mh - sN2 328 m mh) + 2 ^ 24 + 2 ^ 19 +
      2 ^ 11 * rN2 10 mh
  | .b38 => bF2 (sN2 184 m mh) m mh + 2 ^ 16 * (sN2 184 m mh - sN2 328 m mh) + 2 ^ 24 + 2 ^ 18
  | .b98 => bF2 (sN2 184 m mh) m mh + 2 ^ 16 * (sN2 184 m mh - sN2 328 m mh) + 2 ^ 24 + 2 ^ 18 +
      2 ^ 11 * rN2 10 mh + 2 ^ 10
  | .ce8 => bF2 (sN2 184 m mh) m mh + 2 ^ 16 * (sN2 184 m mh - sN2 328 m mh) + 2 ^ 23
  | .d90 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 1 mh)
      (rN2 11 mh != rN2 19 mh) (rN2 26 mh - rN2 20 mh) + 3000
  | .e50 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 1 mh)
      (sN2 264 m mh != sN2 272 m mh) (rN2 26 mh - rN2 20 mh) + 2000
  | .dc8 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 320 m mh - sN2 376 m mh) (sN2 336 m mh)
      (sN2 264 m mh != sN2 272 m mh) (sN2 376 m mh) + 3000
  | .ebc => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 25 mh)
      (sN2 264 m mh != sN2 272 m mh) (rN2 9 mh) + 500
  | .f10 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 25 mh)
      (sN2 264 m mh != sN2 272 m mh) (rN2 9 mh) + 400
  | .f18 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 25 mh)
      (sN2 264 m mh != sN2 272 m mh) (rN2 9 mh) + 300
  | .f48 => bF2 (sN2 184 m mh) m mh + psi2 (sN2 184 m mh) (sN2 328 m mh) (rN2 25 mh)
      (sN2 264 m mh != sN2 272 m mh) (rN2 20 mh) + 356
  | .f68 => bF2 (sN2 184 m mh) m mh + bD2 (sN2 184 m mh) (sN2 328 m mh) (rN2 25 mh) (rN2 22 mh)
      (rN2 23 mh) (sN2 264 m mh != sN2 272 m mh) +
      2 ^ 9 * ((rN2 24 mh - (rN2 25 mh + rN2 23 mh)) / rN2 23 mh) + 2 ^ 13 + 768
  | .f84 => bF2 (sN2 184 m mh) m mh + bD2 (sN2 184 m mh) (sN2 328 m mh) (sN2 336 m mh - rN2 23 mh)
      (rN2 22 mh) (rN2 23 mh) (sN2 264 m mh != sN2 272 m mh) + 256
  | .d0 | .d1 | .d2 | .d3 => bF2 (sN2 184 m mh) m mh + bE2 (sN2 184 m mh) (sN2 328 m mh)
      (sN2 336 m mh - sN2 312 m mh) (sN2 344 m mh) (sN2 312 m mh) (sN2 264 m mh != sN2 272 m mh) (rN2 12 mh)

/-! ## Start states -/

/-- The loop head's and the comparator return's run reads `items[indexA]` (`B9057+0x568c`):
region 0 the frame, region 1 that element (read only); `s11` (`items.ptr`) is region 1's base
less `X`, the offset the run adds (`24·a3` at the head, `s6 − s5` at the return). -/
def SIx (X : Sym) : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 27 then some (.bin .sub (.ptr 1 0) X) else none) [frameR cfg, elemR] []

/-- `SIx`'s environment: the element at `items.ptr + off`. -/
def envIx (off : Machine → Word) (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (mh.reg 27 + off mh, 24)]

/-- The head's offset `24·a3`. -/
def ixHead (mh : Machine) : Word := w (24 * (mh.reg 13).toNat)
/-- The return's offset `s6 − s5`. -/
def ixRet (mh : Machine) : Word := mh.reg 22 - mh.reg 21

/-- The drop's `blockSwap(blockA.start, minA, K)` loop (`B9057+0x578c`, element `a0` of the block):
the elements `blockA.start + a0` (through `ra + 24·a0`), `minA + a0` (`a1 − 11`), `items[indexA]`
(`s5`, the exit's swap) and `items[blockA.start]` (`ra` reloaded from slot 384 for the exit). One
state per case: `d0` `a0 = 0` (`ra` the block's element itself, `a0` the literal `0`), `minA ≠
blockA.start`; `d1` `a0 ≥ 1` (`ra` region 1's base less `24·a0`, slot 384 region 4), `minA ≠
blockA.start`; `d2`, `d3` the same with `minA = blockA.start` (`a1 − 11` in region 1). -/
def SD0 : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 1 then some (.ptr 1 0) else if i = 10 then some (.lit 0) else if i = 11 then some (.ptr 2 11)
    else if i = 21 then some (.ptr 3 0) else none) [frameR cfg, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 1 0⟩]
def SD1 : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 1 then some (.bin .sub (.ptr 1 0) (ix24 10)) else if i = 11 then some (.ptr 2 11)
    else if i = 21 then some (.ptr 3 0) else none) [frameR cfg, elemW, elemW, elemW, elemW]
    [⟨0, 384, 8, .ptr 4 0⟩]
def SD2 : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 1 then some (.ptr 1 0) else if i = 10 then some (.lit 0) else if i = 11 then some (.ptr 1 11)
    else if i = 21 then some (.ptr 2 0) else none) [frameR cfg, elemW, elemW] [⟨0, 384, 8, .ptr 1 0⟩]
def SD3 : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 0) else if i = 8 then some (.ptr 0 cfg.fs)
    else if i = 1 then some (.bin .sub (.ptr 1 0) (ix24 10)) else if i = 11 then some (.ptr 1 11)
    else if i = 21 then some (.ptr 2 0) else none) [frameR cfg, elemW, elemW, elemW] [⟨0, 384, 8, .ptr 3 0⟩]

/-- `blockA.start + a0` as `ra + 24·a0`. -/
def dCur (mh : Machine) : Word := mh.reg 1 + w (24 * (mh.reg 10).toNat)

def envD0 (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (mh.reg 1, 24), (mh.reg 11 - w 11, 24), (mh.reg 21, 24)]
def envD1 (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (dCur mh, 24), (mh.reg 11 - w 11, 24), (mh.reg 21, 24), (mh.reg 1, 24)]
def envD2 (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (mh.reg 1, 24), (mh.reg 21, 24)]
def envD3 (m mh : Machine) : Env :=
  entryEnv mh [(frame cfg m, cfg.fs), (dCur mh, 24), (mh.reg 21, 24), (mh.reg 1, 24)]

/-- The phase's start state and environment. -/
def S2.S : S2 → SState
  | .b98 => SSw 21 11 11 11
  | .e50 => SIx (ix24 13)
  | .ebc => SIx (.bin .sub (.var 22) (.var 21))
  | .d0 => SD0
  | .d1 => SD1
  | .d2 => SD2
  | .d3 => SD3
  | _ => SF cfg

def S2.env (m mh : Machine) : S2 → Env
  | .b98 => envSw 21 11 11 11 m mh
  | .e50 => envIx ixHead m mh
  | .ebc => envIx ixRet m mh
  | .d0 => envD0 m mh
  | .d1 => envD1 m mh
  | .d2 => envD2 m mh
  | .d3 => envD3 m mh
  | _ => envF cfg m mh

/-! ## The cuts -/

/-- A cut of segment 2. -/
def cs2 (ph : S2) : Cut Machine := ⟨ph.pc, ph.S, (s2F ph).A, fun m mh => ph.env m mh, fun m mh => ph.bud m mh⟩

/-- `B9057+0x578c`'s alternatives (`alt` 1–3, plan indices 392–394; `d0` is alt 0). -/
def cs2d1 : Cut Machine := { cs2 .d1 with alt := 1 }
def cs2d2 : Cut Machine := { cs2 .d2 with alt := 2 }
def cs2d3 : Cut Machine := { cs2 .d3 with alt := 3 }

/-- A segment-2 cut in `SF`. -/
theorem s2_cut {ph : S2} {m mh : Machine} (hA : (s2F ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨_, hp, hpc, hc, -⟩ := s2F_A hA
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057.S2
