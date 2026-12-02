import ZesuExec.Fn.SortBlock.C9057.IpS4Lib

/-!
# `sort.block.block__anon_9057`: the rolling loop's tail and the last merge (S33 segment 4)

As `C10553/Ip3FormsB.lean`'s phases `bef8` … `c064` and `c0e4` … `c554`, re-derived for 9057's code
(block.zig 678–706). Variables (`IpS4Items.lean`): `x 0 = g`, `x 1 = D`, `x 2 = j`, `x 3 = s`, the
rolling state `x 4 = lr`, `x 5 = lbl`, `x 6 = bAe`, `x 7 = bBs`, `x 8 = bBe`, `x 9 = ix`, a phase's
own from `x 10`.

* The uneven rotation `mem.rotate(items[blockA.start .. blockB.end], blockB.start − blockA.start)`
  (block.zig 678), three inlined reversals: `r1` (`B9057+0x6bd4`, `[bs, bBs)`, `t = x 12` pairs done),
  `r2` (`B9057+0x6dc8`, `[bBs, bBe)`), `rj` (`B9057+0x6f28`, between), `r3` (`B9057+0x6f78`,
  `[bs, bBe)`), `rd` (`B9057+0x70d8`, all three done; the rolling state is still the one before the
  rotation, the code updates `blockA`, `lastB`, `blockB` on the way to the loop head
  `B9057+0x55f8`).
* The roll's `blockSwap(blockA.start, blockB.start, block_size)` (block.zig 686): `bw`
  (`B9057+0x7180`, `t = x 12` items exchanged).
* The last merge (block.zig 703–706): `f0` (`B9057+0x7390`, the choice); `mergeExternal`: `e0`
  (`B9057+0x73cc`, after an A element, `x 10` of `lastA` and `x 11` of B merged), `e1`
  (`B9057+0x7414`, `x 12` more B elements since), `e2` (`B9057+0x7428`, the comparator returned);
  `mergeInternal`: `i0` (`B9057+0x752c`, after an A element), `i1` (`B9057+0x7570`, after a B
  element), `i2` (`B9057+0x7584`, the comparator returned), `i3`/`i4` (`B9057+0x759c`/`B9057+0x75c4`,
  `mem.swap` returned: a B / an A element moved), `i5` (`B9057+0x75e4`, the merge loop done),
  `i6` (`B9057+0x7664`, the closing `blockSwap`, `x 12` items exchanged).

Frame slots beyond `ip3S` and the pair body's (232, 216, 208 = `B.end`): the rolling state
`s4RS` (8 `B.end − K`, 24 `&items[bBs]`, 184 `B.end`, 264/272 `blockB`, 296 `indexA`, 304/328
`lastA`, 320/352 `blockA`), the rotation's (360 `blockB`'s length, 384 `&items[bs]`, 344
`bBe − bs`, 376/368 `8·bBe`, `32·bBe`), `mergeInternal`'s (376 `lastA`'s length, 384/368 `8·la`,
`32·la`).

Budgets: the pair's floor `bF9 e` (the `done` budget `bPq 64` at `ra = e`) plus, in the rolling
loop, 10553's potential `psi4` (`2^14` per element from `lastA` and from `blockA` to `B.end`, `2^14`
more per element from `blockA` while the uneven rotation may come, `2^9` per element of `lastB`)
after the step and `2^11` per element exchange left; in the merge, `2^11` per element left.
-/

namespace ZesuExec.Fn.SortBlock.C9057.S4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe pn0 pnn pfl neg)

/-! ## Phases -/

inductive S4
  | r1 | r2 | rj | r3 | rd | bw | f0 | e0 | e1 | e2 | i0 | i1 | i2 | i3 | i4 | i5 | i6
  deriving DecidableEq, Repr

/-- The phase's cut point. -/
def S4.pc : S4 → Nat
  | .r1 => addr% B9057 + 0x6bd4
  | .r2 => addr% B9057 + 0x6dc8
  | .rj => addr% B9057 + 0x6f28
  | .r3 => addr% B9057 + 0x6f78
  | .rd => addr% B9057 + 0x70d8
  | .bw => addr% B9057 + 0x7180
  | .f0 => addr% B9057 + 0x7390
  | .e0 => addr% B9057 + 0x73cc
  | .e1 => addr% B9057 + 0x7414
  | .e2 => addr% B9057 + 0x7428
  | .i0 => addr% B9057 + 0x752c
  | .i1 => addr% B9057 + 0x7570
  | .i2 => addr% B9057 + 0x7584
  | .i3 => addr% B9057 + 0x759c
  | .i4 => addr% B9057 + 0x75c4
  | .i5 => addr% B9057 + 0x75e4
  | .i6 => addr% B9057 + 0x7664

section
variable (m : Machine) (x : Vars)

/-- The rolling state's slots. -/
def s4RS : List (Nat × Word) :=
  [(8, w (ye m x - yK m x)), (24, ip m (x 7)), (184, w (ye m x)), (264, w (x 7)), (272, w (x 8)),
    (296, w (x 9)), (304, w (yla m x + yll m x)), (320, w (ybs m x)), (328, w (yla m x)),
    (352, w (x 6))]

/-- The rotation's slots once the second reversal is set up. -/
def s4RT : List (Nat × Word) :=
  [(360, w (x 8 - x 7)), (384, ip m (ybs m x)), (344, w (x 8 - ybs m x)), (376, w (8 * x 8)),
    (368, w (32 * x 8))]

/-- `mergeInternal`'s slots from the merge's start on (`8·la`, `32·la`); `lastA`'s length (376) is
stored only on the way into the merge loop (`B9057+0x752c`), not when `B` is empty at the start
(`B9057+0x7390` → `B9057+0x75e4`), so the loop's phases `i0` … `i4` list it and `i5`, `i6` do not. -/
def s4MI : List (Nat × Word) :=
  [(384, w (8 * yla m x)), (368, w (32 * yla m x))]

/-- The phase's registers. -/
def S4.regs : S4 → List (Nat × Word)
  | .r1 => [(10, ip m (x 7)), (11, ip m (ybs m x)), (12, w (x 7 - ybs m x)),
      (13, w ((x 7 - ybs m x) / 2 - x 12)), (14, w (x 12))]
  | .r2 => [(10, ip m (x 7)), (15, w ((x 8 - x 7) / 2 - x 12)), (16, w (x 12)),
      (17, ip m (x 8 - 1 - x 12) + w 12)]
  | .rj => []
  | .r3 => [(10, ip m (ybs m x)), (12, ip m (x 8 - 1 - x 12) + w 12),
      (14, w ((x 8 - ybs m x) / 2 - x 12)), (15, w (x 12))]
  | .rd => []
  | .bw => [(1, ip m (ybs m x)), (10, ip m (x 7)), (11, w (x 12)), (12, w (yK m x - x 12)),
      (27, ptr m)]
  | .f0 => [(13, w (ye m x)), (15, w (yla m x + yll m x)), (18, w (yla m x)), (26, w (yll m x)),
      (27, ptr m)]
  | .e0 => [(15, w (yla m x + yll m x + x 11)), (18, w (yla m x + x 10 + x 11)), (19, w (x 10)),
      (22, neg (ye m x)), (26, w (yll m x)), (27, ptr m)]
  | .e1 => [(9, ip m (yla m x + x 10 + x 11 + x 12)), (10, neg (x 12)), (18, w (yla m x + x 10 + x 11)),
      (19, w (x 10)), (20, cpk m (x 10)), (21, ip m (yla m x + yll m x + x 11 + x 12)),
      (22, neg (ye m x)), (24, w (yla m x + yll m x + x 11) - w (ye m x)),
      (25, w (yla m x + yll m x + x 11)), (26, w (yll m x)), (27, ptr m)]
  | .e2 => [(9, ip m (yla m x + x 10 + x 11 + x 12)), (18, w (yla m x + x 10 + x 11)),
      (19, w (x 10)), (20, cpk m (x 10)), (21, ip m (yla m x + yll m x + x 11 + x 12)),
      (22, neg (ye m x)), (23, neg (x 12)), (24, w (yla m x + yll m x + x 11) - w (ye m x)),
      (25, w (yla m x + yll m x + x 11)), (26, w (yll m x)), (27, ptr m)]
  | .i0 => [(9, w (x 11)), (15, w (yla m x + yll m x)), (19, ip m (yla m x)), (23, w (yla m x)),
      (24, w (ye m x - (yla m x + yll m x))), (25, w (x 10)), (26, w (x 10 + x 11)),
      (27, ip m (yla m x + yll m x))]
  | .i1 => [(9, w (x 11)), (10, w (x 10 + x 11 + 1)), (18, w (yla m x + yll m x)), (19, ip m (yla m x)),
      (20, ip m (yb2s m x + x 10)), (21, ip m (yla m x + x 10 + x 11)),
      (22, ip m (yla m x + yll m x + x 11)), (23, w (yla m x)),
      (24, w (ye m x - (yla m x + yll m x))), (25, w (x 10)), (27, ip m (yla m x + yll m x))]
  | .i2 | .i3 | .i4 => [(9, w (x 11)), (18, w (yla m x + yll m x)), (19, ip m (yla m x)),
      (20, ip m (yb2s m x + x 10)), (21, ip m (yla m x + x 10 + x 11)),
      (22, ip m (yla m x + yll m x + x 11)), (23, w (yla m x)),
      (24, w (ye m x - (yla m x + yll m x))), (25, w (x 10)), (26, w (x 10 + x 11 + 1)),
      (27, ip m (yla m x + yll m x))]
  | .i5 => [(15, w (yla m x + yll m x)), (23, w (yla m x)), (25, w (x 10)), (26, w (x 10 + x 11))]
  | .i6 => [(1, w (ye m x)), (10, w (yll m x - x 10 - x 12)), (11, ip m (yb2s m x + x 10 + x 12) + w 11),
      (12, ip m (yla m x + x 10 + x 11 + x 12) + w 11), (27, ptr m)]

/-- The phase's frame slots beyond `ip3S`. -/
def S4.slots (ph : S4) : List (Nat × Word) :=
  IpH9.slots m (x 0) (x 1) (x 2) .b0 ++ [(208, w (ye m x))] ++
  match ph with
  | .r1 => s4RS m x ++ [(360, w (x 8 - x 7)), (384, ip m (ybs m x))]
  | .r2 | .rj | .r3 | .rd => s4RS m x ++ s4RT m x
  | .bw => s4RS m x ++ [(384, ip m (ybs m x))]
  | .f0 | .e0 | .e1 | .e2 => []
  | .i0 | .i1 | .i2 | .i3 | .i4 => s4MI m x ++ [(376, w (yll m x))]
  | .i5 | .i6 => s4MI m x

end

section
variable (m mh : Machine) (x : Vars)

/-- The first reversal `[bs, bBs)` done. -/
abbrev yR1 (Gr : Nat → Nat → Byte) : Nat → Nat → Byte :=
  revG Gr (ybs m x) (x 7 - ybs m x) ((x 7 - ybs m x) / 2)
/-- The second `[bBs, bBe)` done. -/
abbrev yR2 (Gr : Nat → Nat → Byte) : Nat → Nat → Byte :=
  revG (yR1 m x Gr) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)

/-- `mergeExternal` at `ai`, `bi`. -/
abbrev YMx (Gp Gr G Ch : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  yll m x ≤ 512 ∧
  MergeAt cfg.E cfg.key (yP m x) Gr G (yla m x) (yll m x) (yL m x Gp) (yYf m x Gr) ai bi ∧
  MergeX cfg.E (yP m x) Gr G Ch (yll m x) (yL m x Gp)

/-- `mergeInternal` at `ai`, `bi`. -/
abbrev YMi (Gp Gr G : Nat → Nat → Byte) (ai bi : Nat) : Prop :=
  512 < yll m x ∧
  MergeAt cfg.E cfg.key (yP m x) Gr G (yla m x) (yll m x) (yL m x Gp) (yYf m x Gr) ai bi ∧
  MergeI cfg.E (yP m x) Gr G (yla m x) (yll m x) (yL m x Gp) ai bi

/-- The phase's items. -/
def S4.P : S4 → Prop
  | .r1 => YStep m mh x (fun _ Gr G => x 8 - x 7 < yK m x ∧ x 12 < (x 7 - ybs m x) / 2 ∧
      G = revG Gr (ybs m x) (x 7 - ybs m x) (x 12))
  | .r2 => YStep m mh x (fun _ Gr G => x 8 - x 7 < yK m x ∧ x 12 < (x 8 - x 7) / 2 ∧
      G = revG (yR1 m x Gr) (x 7) (x 8 - x 7) (x 12))
  | .rj => YStep m mh x (fun _ Gr G => x 8 - x 7 < yK m x ∧ G = yR2 m x Gr)
  | .r3 => YStep m mh x (fun _ Gr G => x 8 - x 7 < yK m x ∧ x 12 < (x 8 - ybs m x) / 2 ∧
      G = revG (yR2 m x Gr) (ybs m x) (x 8 - ybs m x) (x 12))
  | .rd => YStep m mh x (fun _ Gr G => x 8 - x 7 < yK m x ∧
      G = revG (yR2 m x Gr) (ybs m x) (x 8 - ybs m x) ((x 8 - ybs m x) / 2))
  | .bw => YStep m mh x (fun _ Gr G => yK m x ≤ x 8 - x 7 ∧ x 12 < yK m x ∧
      G = bswapG Gr (ybs m x) (x 7) (x 12))
  | .f0 => YFin m mh x (fun _ Chr Gr Ch G => G = Gr ∧ Ch = Chr)
  | .e0 => YFin m mh x (fun Gp _ Gr Ch G => YMx m x Gp Gr G Ch (x 10) (x 11) ∧ x 10 < yll m x ∧
      x 11 < (yYf m x Gr).length)
  | .e1 => YFin m mh x (fun Gp _ Gr Ch G => YMx m x Gp Gr G Ch (x 10) (x 11 + x 12) ∧
      x 10 < yll m x ∧ x 11 + x 12 < (yYf m x Gr).length)
  | .e2 => YFin m mh x (fun Gp _ Gr Ch G => YMx m x Gp Gr G Ch (x 10) (x 11 + x 12) ∧
      x 10 < yll m x ∧ x 11 + x 12 < (yYf m x Gr).length ∧
      mh.reg 10 = AeLessThan.res (ltBy cfg.key (row cfg.E G (yla m x + yll m x + x 11 + x 12))
        (row cfg.E Ch (x 10))))
  | .i0 | .i1 => YFin m mh x (fun Gp _ Gr _ G => YMi m x Gp Gr G (x 10) (x 11) ∧ x 10 < yll m x ∧
      x 11 < (yYf m x Gr).length)
  | .i2 => YFin m mh x (fun Gp _ Gr _ G => YMi m x Gp Gr G (x 10) (x 11) ∧ x 10 < yll m x ∧
      x 11 < (yYf m x Gr).length ∧
      mh.reg 10 = AeLessThan.res (lt4 G (yla m x + yll m x + x 11) (yb2s m x + x 10)))
  | .i3 => YFin m mh x (fun Gp _ Gr _ G => ∃ Gm, YMi m x Gp Gr Gm (x 10) (x 11) ∧ x 10 < yll m x ∧
      x 11 < (yYf m x Gr).length ∧ lt4 Gm (yla m x + yll m x + x 11) (yb2s m x + x 10) = true ∧
      G = swapE Gm (yla m x + x 10 + x 11) (yla m x + yll m x + x 11))
  | .i4 => YFin m mh x (fun Gp _ Gr _ G => ∃ Gm, YMi m x Gp Gr Gm (x 10) (x 11) ∧ x 10 < yll m x ∧
      x 11 < (yYf m x Gr).length ∧ lt4 Gm (yla m x + yll m x + x 11) (yb2s m x + x 10) = false ∧
      G = swapE Gm (yla m x + x 10 + x 11) (yb2s m x + x 10))
  | .i5 => YFin m mh x (fun Gp _ Gr _ G => YMi m x Gp Gr G (x 10) (x 11) ∧
      (x 10 = yll m x ∨ x 11 = (yYf m x Gr).length))
  | .i6 => YFin m mh x (fun Gp _ Gr _ G => ∃ Gm, YMi m x Gp Gr Gm (x 10) (x 11) ∧
      x 11 = (yYf m x Gr).length ∧ x 12 < yll m x - x 10 ∧
      G = bswapG Gm (yla m x + x 10 + x 11) (yb2s m x + x 10) (x 12))

end

/-! ## Start states -/

/-- The phase's start state: `SF`, `SIx` for the element loops, `SEl` after `mergeExternal`'s
comparator (`s5` the B element, `s4` the cache's, `s1` the destination). -/
def S4.S : S4 → SState
  | .r1 => SIx 11 (.bin .sub (.ptr 0 0) (ix24 14)) 10 (.bin .sub (.ptr 1 0) (ix24n 14))
  | .r2 => SIx 10 (.bin .sub (.ptr 0 0) (ix24 16)) 17 (.ptr 1 12)
  | .r3 => SIx 10 (.bin .sub (.ptr 0 0) (ix24 15)) 12 (.ptr 1 12)
  | .bw => SIx 1 (.bin .sub (.ptr 0 0) (ix24 11)) 10 (.bin .sub (.ptr 1 0) (ix24 11))
  | .e2 => SEl 21 20 9
  | .i6 => SIx 11 (.ptr 0 11) 12 (.ptr 1 11)
  | _ => SF cfg

/-- The two items of an element loop (`SIx`): their indices. -/
def S4.ix (m : Machine) (x : Vars) : S4 → Nat × Nat
  | .r1 => (ybs m x + x 12, x 7 - 1 - x 12)
  | .r2 => (x 7 + x 12, x 8 - 1 - x 12)
  | .r3 => (ybs m x + x 12, x 8 - 1 - x 12)
  | .bw => (ybs m x + x 12, x 7 + x 12)
  | .i6 => (yb2s m x + x 10 + x 12, yla m x + x 10 + x 11 + x 12)
  | _ => (0, 0)

/-! ## The forms -/

/-- A cut of segment 4 at phase `ph`. -/
def s4F (ph : S4) : Form Machine where
  pc := ph.pc
  nv := 13
  regs := fun m x => ph.regs m x
  facts := [preF, commonF,
    ⟨.lin, "level", fun m x _ => LvOk m (x 0) (x 1), none⟩,
    ⟨.lin, "inplace", fun m x _ => IpOk9 m (x 0) (x 1) (x 3) (x 2), none⟩,
    ⟨.mem, "slots", fun m x mh => SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ ph.slots m x),
      none⟩,
    ⟨.atom, "items", fun m x mh => ph.P m mh x, none⟩]

/-- What `s4F` says, as a proposition over the 13 variables. -/
def S4A (ph : S4) (m mh : Machine) : Prop :=
  ∃ x : Vars, Pre cfg m ∧ mh.pc.toNat = ph.pc ∧ Common cfg m mh ∧ LvOk m (x 0) (x 1) ∧
    IpOk9 m (x 0) (x 1) (x 3) (x 2) ∧
    SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ ph.slots m x) ∧
    ph.P m mh x ∧ RegsAre mh (ph.regs m x)

theorem s4_exs_elim {n : Nat} {P : Vars → Prop} : ∀ {Q : Prop}, (∀ x, P x → Q) → Exs n P → Q := by
  induction n generalizing P with
  | zero => intro Q h hx; exact h _ hx
  | succ n ih => intro Q h ⟨a, hx⟩; exact ih (fun x hx' => h _ hx') hx

theorem s4F_A {ph : S4} {m mh : Machine} (h : (s4F ph).A m mh) : S4A ph m mh := by
  obtain ⟨hpc, hx⟩ := h
  refine s4_exs_elim (fun x hb => ?_) hx
  simp only [Form.body, s4F, Facts, Slots] at hb
  obtain ⟨hr, -, hp, hc, hl, hi, hs, ht, -⟩ := hb
  exact ⟨x, hp, hpc, hc, hl, hi, hs, ht, regsAre_iff.mpr hr⟩

theorem s4_exs_intro : ∀ {n : Nat} {P : Vars → Prop} (x : Vars), (∀ j, n ≤ j → x j = 0) → P x → Exs n P
  | 0, P, x, h0, hx => by
    have : x = fun _ => 0 := funext fun j => h0 j (Nat.zero_le j)
    subst this; exact hx
  | n + 1, P, x, h0, hx => by
    refine ⟨x 0, s4_exs_intro (fun j => x (j + 1)) (fun j hj => h0 (j + 1) (by omega)) ?_⟩
    have : Vars.cons (x 0) (fun j => x (j + 1)) = x := funext fun j => by cases j <;> rfl
    rw [this]; exact hx

/-- The first 13 variables of `x`, the rest `0`. -/
def vars13 (x : Vars) : Vars := fun j => if j < 13 then x j else 0

theorem vars13_tail (x : Vars) : ∀ j, 13 ≤ j → vars13 x j = 0 := fun j hj => by
  simp only [vars13]; rw [if_neg (by omega)]

/-- The converse of `s4F_A`, at a witness that vanishes from `13` on (use `vars13`). -/
theorem s4F_of {ph : S4} {m mh : Machine} (x : Vars) (hx : ∀ j, 13 ≤ j → x j = 0)
    (hp : Pre cfg m) (hpc : mh.pc.toNat = ph.pc) (hc : Common cfg m mh) (hl : LvOk m (x 0) (x 1))
    (hi : IpOk9 m (x 0) (x 1) (x 3) (x 2))
    (hs : SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ ph.slots m x))
    (hP : ph.P m mh x) (hR : RegsAre mh (ph.regs m x)) : (s4F ph).A m mh := by
  refine ⟨hpc, s4_exs_intro x hx ?_⟩
  simp only [Form.body, s4F, Facts, Slots]
  exact ⟨regsAre_iff.mp hR, trivial, hp, hc, hl, hi, hs, hP, trivial⟩

/-! ## Budgets -/

/-- Register `r`, frame slot `o`, `−r` as numbers. -/
def rN4 (r : Nat) (mh : Machine) : Nat := (mh.reg (Fin.ofNat 32 r)).toNat
def sN4 (o : Nat) (m mh : Machine) : Nat := MergeInPlace.u64 mh (frame cfg m) o
def tN4 (r : Nat) (mh : Machine) : Nat := (0 - mh.reg (Fin.ofNat 32 r)).toNat

/-- The pair's floor: the `done` budget (`bPq 64`) at `B.end = eN`. -/
def bF9 (eN : Nat) (m mh : Machine) : Nat := bI0 m mh + 2 ^ 27 * (len m - eN) + 2 ^ 21 + 64

/-- The rolling potential (10553's `psi`). -/
def psi4 (e la bs : Nat) (u : Bool) (lbl : Nat) : Nat :=
  2 ^ 14 * (e - la) + 2 ^ 14 * (e - bs) + (if u then 2 ^ 14 * (e - bs) else 0) + 2 ^ 9 * lbl + 2 ^ 22

/-- After the uneven rotation: `blockA` moved by `blockB`'s length (slot 360), which is `lastB`. -/
def bRd (m mh : Machine) : Nat :=
  bF9 (sN4 208 m mh) m mh + psi4 (sN4 208 m mh) (sN4 328 m mh) (sN4 320 m mh + sN4 360 m mh) false
    (sN4 360 m mh) + 2100

def S4.bud (m mh : Machine) : S4 → Nat
  | .r1 => bRd m mh + 2 ^ 11 * ((sN4 272 m mh - sN4 320 m mh) / 2) + 400 + 2 ^ 11 * (sN4 360 m mh / 2) +
      200 + 2 ^ 11 * rN4 13 mh + 200
  | .r2 => bRd m mh + 2 ^ 11 * (sN4 344 m mh / 2) + 400 + 2 ^ 11 * rN4 15 mh + 200
  | .rj => bRd m mh + 2 ^ 11 * (sN4 344 m mh / 2) + 400
  | .r3 => bRd m mh + 2 ^ 11 * rN4 14 mh + 200
  | .rd => bRd m mh
  | .bw => bF9 (sN4 208 m mh) m mh + psi4 (sN4 208 m mh) (sN4 328 m mh) (sN4 320 m mh + sN4 312 m mh)
      true (sN4 312 m mh) + 3000 + 2 ^ 11 * rN4 12 mh
  | .f0 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - rN4 18 mh) + 2 ^ 20
  | .e0 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - rN4 18 mh) + 1024
  | .e1 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 18 mh + tN4 10 mh)) + 900
  | .e2 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 18 mh + tN4 23 mh)) + 400
  | .i0 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 23 mh + rN4 26 mh)) + 2000
  | .i1 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 23 mh + rN4 9 mh + rN4 25 mh)) + 1900
  | .i2 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 23 mh + rN4 9 mh + rN4 25 mh)) + 1400
  | .i3 | .i4 =>
      bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (sN4 208 m mh - (rN4 23 mh + rN4 9 mh + rN4 25 mh)) + 1300
  | .i5 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * (rN4 15 mh - rN4 23 mh - rN4 25 mh) + 1100
  | .i6 => bF9 (sN4 208 m mh) m mh + 2 ^ 11 * rN4 10 mh + 1024

/-! ## Environments and cuts -/

/-- The phase's environment: `envIx` at the two items of an element loop, `envEl` after the
comparator, else `envF`. -/
def S4.env (ph : S4) (m mh : Machine) : Env :=
  match ph with
  | .r1 => envIx (mh.reg 11 + mh.reg 14 * w 24) (mh.reg 10 - (mh.reg 14 + 1) * w 24) m mh
  | .r2 => envIx (mh.reg 10 + mh.reg 16 * w 24) (mh.reg 17 - w 12) m mh
  | .r3 => envIx (mh.reg 10 + mh.reg 15 * w 24) (mh.reg 12 - w 12) m mh
  | .bw => envIx (mh.reg 1 + mh.reg 11 * w 24) (mh.reg 10 + mh.reg 11 * w 24) m mh
  | .e2 => envEl 21 20 9 m mh
  | .i6 => envIx (mh.reg 11 - w 11) (mh.reg 12 - w 11) m mh
  | _ => envF cfg m mh

/-- A cut of segment 4. -/
def c4 (ph : S4) : Cut Machine := ⟨ph.pc, ph.S, (s4F ph).A, fun m mh => ph.env m mh, fun m mh => ph.bud m mh⟩

/-- A segment-4 cut whose state is `SF`. -/
theorem s4_cut {ph : S4} (hS : ph.S = SF cfg) (he : ∀ m mh, ph.env m mh = envF cfg m mh)
    {m mh : Machine} (hA : (s4F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧ RodataLoaded imageC mh ∧
      mh.pc.toNat = ph.pc := by
  obtain ⟨x, hp, hpc, hc, -⟩ := s4F_A hA
  rw [hS, he]
  exact ⟨(cutF_facts hp hc).1, (cutF_facts hp hc).2, hc.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057.S4
