import ZesuExec.Fn.SortBlock.C9057.QwCpy
import ZesuExec.Fn.SortBlock.C10553.QwModel

/-!
# `sort.block.block__anon_9057`: the 4-way and 2-way branches' `memcpy` calls (programme plan S28)

The leaves that call `memcpy` between the items and the cache (`cpyIC9`, `cpyCI9`, `cpyQ_pre9` of
`QwCpy.lean`), with the model steps of `C10553/QwModel.lean`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (Inv MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk cpyG pa pb pe pnn pfl)

set_option maxRecDepth 8000

theorem cpk0 {m : Machine} : cbase m = cpk m 0 := by
  rw [cpk, Nat.mul_zero]; exact (BitVec.add_zero _).symm

/-- Registers kept by a callee that keeps all of them. -/
theorem qRegsEq {m' m'' : Machine} (hk : ∀ r, m''.reg r = m'.reg r) :
    ∀ {L : List (Nat × Word)}, RegsAre m' L → RegsAre m'' L
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨(hk _).trans h1, qRegsEq hk h2⟩

/-- The four ranges of the quad are sorted. -/
theorem qrS {m : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte}
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc)
    (hj4 : (4 * j + 4) * g ≤ D) (k : Nat) (hk : k < 4) : MergeInPlace.Sorted cfg.key (qr m D g j Gc k) :=
  qinv_quad hinv hj4 k hk

/-- A register of `envF` (or any entry env) by its value. -/
theorem vF {m mh : Machine} {r : Nat} {v : Word} (hr32 : r < 32) (h : mh.reg (Fin.ofNat 32 r) = v) :
    (Sym.var r).eval (envF cfg m mh) = v := by
  rw [Sym.eval_var, envF_vars cfg m mh r hr32]; exact h

/-- `24·n` as `(x << 5) - (x << 3)`. -/
theorem w24s {env : Env} {x : Sym} {n : Nat} (hx : x.eval env = w n) (hn : n < 2 ^ 58) :
    (Sym.bin .sub (.bin .sll x (.lit 5)) (.bin .sll x (.lit 3))).eval env = w (24 * n) := by
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hx]; exact w24 n hn

theorem subS {env : Env} {x y : Sym} {a b : Nat} (hx : x.eval env = w a) (hy : y.eval env = w b)
    (h : b ≤ a) (ha : a < 2 ^ 64) : (Sym.bin .sub x y).eval env = w (a - b) := by
  simp only [Sym.eval_bin, BinOp.eval, hx, hy]; exact wsub h ha

/-- `cpk`, `ip` plus `24·n`. -/
theorem addCpk {env : Env} {x y : Sym} {m : Machine} {k n : Nat} (hx : x.eval env = cpk m k)
    (hy : y.eval env = w (24 * n)) : (Sym.bin .add x y).eval env = cpk m (k + n) := by
  simp only [Sym.eval_bin, BinOp.eval, hx, hy]; exact cpk_add k n

theorem addIp {env : Env} {x y : Sym} {m : Machine} {k n : Nat} (hx : x.eval env = ip m k)
    (hy : y.eval env = w (24 * n)) : (Sym.bin .add x y).eval env = ip m (k + n) := by
  simp only [Sym.eval_bin, BinOp.eval, hx, hy]; exact ip_add k n

theorem cpkS {m mh : Machine} : (Sym.ptr 0 392).eval (envF cfg m mh) = cpk m 0 := qPtr392.trans cpk0

/-- The cache, kept by a run from `SF` writing the frame below it. -/
theorem cacheKeep9 {m mh m' : Machine} {ss : SState} {Ch : Nat → Nat → Byte}
    (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => decide (x.off + x.n ≤ 392)) = true) (hC : CacheIs m mh Ch) :
    CacheIs m m' Ch := by
  intro e he o ho
  simp only [cfgE] at ho
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  have := hm.mem 0 (392 + (24 * e + o)) hr (by simp [envF, entryEnv, Env.size, cfg_fs]; omega)
  rw [hb] at this
  have hC0 := hC e he o (by simp only [cfgE]; omega)
  rw [cbase, add_w_add] at hC0
  show m'.mem (frame cfg m + w 392 + w (24 * e + o)) = _
  rw [add_w_add, this]
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by
    simp only [List.all_eq_true, decide_eq_true_eq] at hw
    have := hw x hx
    simp only [Write.covers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
    intro _; omega]
  show some ((mh.mem ((envF cfg m mh).base 0 + w (392 + (24 * e + o)))).getD 0) = _
  rw [hb]; exact congrArg _ (by rw [show (392 + (24 * e + o)) = 392 + (cfg.E * e + o) from rfl, hC0]; rfl)

/-- Rows `[a, c)`: `A1 ++ B1`; `[c, e)`: `A2 ++ B2`; `[a, e)`: all four. -/
theorem qr_split9 {m : Machine} {g D j : Nat} (G : Nat → Nat → Byte) (hlv : LvOk m g D) (hq : QwOk m g D)
    (hj : 4 * j * g < D) :
    rowsAt cfg.E G (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) = qr m D g j G 0 ++ qr m D g j G 1 ∧
    rowsAt cfg.E G (qv m D g j 2) (qv m D g j 4 - qv m D g j 2) = qr m D g j G 2 ++ qr m D g j G 3 ∧
    rowsAt cfg.E G (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) =
      qr m D g j G 0 ++ qr m D g j G 1 ++ (qr m D g j G 2 ++ qr m D g j G 3) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := C10553.quad_bounds hlv hq hj
  have s1 : ∀ x y z, x ≤ y → y ≤ z →
      rowsAt cfg.E G x (z - x) = rowsAt cfg.E G x (y - x) ++ rowsAt cfg.E G y (z - y) := by
    intro x y z hxy hyz
    rw [show z - x = (y - x) + (z - y) by omega, rowsAt_add, show x + (y - x) = y by omega]
  rw [show qr m D g j G 0 = rowsAt cfg.E G (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) from rfl,
    show qr m D g j G 1 = rowsAt cfg.E G (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) from rfl,
    show qr m D g j G 2 = rowsAt cfg.E G (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) from rfl,
    show qr m D g j G 3 = rowsAt cfg.E G (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) from rfl]
  refine ⟨s1 _ _ _ (by omega) (by omega), s1 _ _ _ (by omega) (by omega), ?_⟩
  rw [s1 _ (qv m D g j 2) _ (by omega) (by omega), s1 (qv m D g j 0) (qv m D g j 1) (qv m D g j 2) (by omega) (by omega),
    s1 (qv m D g j 2) (qv m D g j 3) (qv m D g j 4) (by omega) (by omega)]

/-- Stage 3 merged the halves of the cache into `items[a, e)`: the quad is a sorted permutation of
itself. -/
theorem quad_done9 {m : Machine} {g D j : Nat} {Gc Gm Ch : Nat → Nat → Byte} (hlv : LvOk m g D)
    (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc)
    (hout : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) → Gm x o = Gc x o)
    (h1 : St1 m D g j Gc Ch) (h2 : St2 m D g j Gc Ch)
    (h3 : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
      (rowsAt cfg.E Gm (qv m D g j 0) (qv m D g j 4 - qv m D g j 0))) :
    QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) Gm := by
  have hR : len m % D < D := Nat.mod_lt _ hlv.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj4⟩ := C10553.quad_bounds hlv hq hj
  have e4 : ∀ G : Nat → Nat → Byte, lvRows cfg.E G (len m / D) (len m % D) D (4 * g) j =
      rowsAt cfg.E G (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) := fun G => by
    unfold lvRows; rw [lv_four, lv_four, show 4 * (j + 1) = 4 * j + 4 by omega]; rfl
  refine qinv_step hR hinv hj4 (fun x o hx => hout x o (by simpa [qv] using hx)) ⟨?_, ?_⟩
  · rw [e4, e4, (qr_split9 Gc hlv hq hj).2.2]
    exact h3.1.trans (h1.1.append h2.1)
  · rw [e4]; exact h3.2

/-! ## Stage 3 -/

/-- `B9057+0x246c` (`k3`) → `memcpy(items[c..], C2)`: the quad merged in order (`merge_keep`). -/
theorem B9057.leaf_246c_0 : LeafGoal B9057.plan B9057.plan.cuts[220]! (B9057.plan.leaves addr% B9057 + 0x246c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hlt1, hlt2, hout, hrows⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r20, r21, r23, r25, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .qd) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x1ab8 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 2) := (Rotate.reg_at hm' 10).trans (vF (by decide) r20)
  have g11 : m'.reg 11 = cpk m (qv m D g j 2 - qv m D g j 0) := (Rotate.reg_at hm' 11).trans (vF (by decide) r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - qv m D g j 2)) :=
    (Rotate.reg_at hm' 12).trans (w24s (vF (by decide) r9) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1ab8 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · have hout' : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) →
        cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) x o = Gc x o := by
      intro x o hx
      unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
    have hrw : rowsAt cfg.E (cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
        (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) = qC1 m D g j Ch ++ qC2 m D g j Ch := by
      rw [show qv m D g j 4 - qv m D g j 0 = (qv m D g j 2 - qv m D g j 0) + (qv m D g j 4 - qv m D g j 2) by omega,
        rowsAt_add,
        C10553.rowsAt_cpyG_out (d := qv m D g j 2) (n := qv m D g j 4 - qv m D g j 2)
          (k := qv m D g j 0) (l := qv m D g j 2 - qv m D g j 0) _ _ (.inl (by omega)), hrows,
        show qv m D g j 0 + (qv m D g j 2 - qv m D g j 0) = qv m D g j 2 by omega,
        C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    have hX : MergeInPlace.Sorted cfg.key (qC1 m D g j Ch) := hS1.2
    have hY : MergeInPlace.Sorted cfg.key (qC2 m D g j Ch) := hS2.2
    have e1 : qC1 m D g j Ch = rowsAt cfg.E Ch 0 (qv m D g j 2 - qv m D g j 0 - 1) ++
        [row cfg.E Ch (qv m D g j 2 - qv m D g j 0 - 1)] :=
      (C10553.rowsAt_last Ch (by omega)).trans (by rw [Nat.zero_add])
    have e2 : qC2 m D g j Ch = row cfg.E Ch (qv m D g j 2 - qv m D g j 0) ::
        rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0 + 1) (qv m D g j 4 - qv m D g j 2 - 1) :=
      C10553.rowsAt_head Ch (by omega)
    have hM : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
        (rowsAt cfg.E (cpyG Gm Ch (qv m D g j 2) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
          (qv m D g j 0) (qv m D g j 4 - qv m D g j 0)) := by
      rw [hrw]; rw [e1] at hX; rw [e2] at hY; rw [e1, e2]
      exact C10553.merge_keep hX hY hlt2
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨_, quad_done9 hlv hq hj hinv hout' hS1 hS2 hM, hI''⟩, hk''⟩
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1a98` (`rv3`) → `memcpy(items[a..], C2)`: the quad merged reversed (`merge_rot`). -/
theorem B9057.leaf_1a98_0 : LeafGoal B9057.plan B9057.plan.cuts[190]! (B9057.plan.leaves addr% B9057 + 0x1a98)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hlt, hout, hrows⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r20, r21, r23, r25, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .qd) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x1ab8 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 0) := (Rotate.reg_at hm' 10).trans (vF (by decide) r27)
  have g11 : m'.reg 11 = cpk m (0 + (qv m D g j 2 - qv m D g j 0)) :=
    (Rotate.reg_at hm' 11).trans (addCpk cpkS (vF (by decide) r21))
  rw [Nat.zero_add] at g11
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - qv m D g j 2)) := (Rotate.reg_at hm' 12).trans (vF (by decide) r20)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1ab8 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · have hout' : ∀ x o, (x < qv m D g j 0 ∨ qv m D g j 4 ≤ x) →
        cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) x o = Gc x o := by
      intro x o hx
      unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
    have hrw : rowsAt cfg.E (cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
        (qv m D g j 0) (qv m D g j 4 - qv m D g j 0) = qC2 m D g j Ch ++ qC1 m D g j Ch := by
      rw [show qv m D g j 4 - qv m D g j 0 = (qv m D g j 4 - qv m D g j 2) + (qv m D g j 2 - qv m D g j 0) by omega,
        rowsAt_add,
        C10553.rowsAt_cpyG_out (d := qv m D g j 0) (n := qv m D g j 4 - qv m D g j 2)
          (k := qv m D g j 0 + (qv m D g j 4 - qv m D g j 2)) (l := qv m D g j 2 - qv m D g j 0) _ _
          (.inr (Nat.le_refl _)), hrows,
        C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (Nat.le_refl _), Nat.sub_self, Nat.add_zero]
    have hX : MergeInPlace.Sorted cfg.key (qC1 m D g j Ch) := hS1.2
    have hY : MergeInPlace.Sorted cfg.key (qC2 m D g j Ch) := hS2.2
    have e1 : qC1 m D g j Ch = row cfg.E Ch 0 :: rowsAt cfg.E Ch (0 + 1) (qv m D g j 2 - qv m D g j 0 - 1) :=
      C10553.rowsAt_head Ch (by omega)
    have e2 : qC2 m D g j Ch = rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2 - 1) ++
        [row cfg.E Ch (qv m D g j 4 - qv m D g j 0 - 1)] :=
      (C10553.rowsAt_last Ch (by omega)).trans (by
        rw [show qv m D g j 2 - qv m D g j 0 + (qv m D g j 4 - qv m D g j 2) - 1 = qv m D g j 4 - qv m D g j 0 - 1 by
          omega])
    have hM : MergeOf cfg.key (qC1 m D g j Ch) (qC2 m D g j Ch)
        (rowsAt cfg.E (cpyG Gm Ch (qv m D g j 0) (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2))
          (qv m D g j 0) (qv m D g j 4 - qv m D g j 0)) := by
      rw [hrw]; rw [e1] at hX; rw [e2] at hY; rw [e1, e2]
      exact C10553.merge_rot hX hY hlt
    exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨_, quad_done9 hlv hq hj hinv hout' hS1 hS2 hM, hI''⟩, hk''⟩
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x2324` (`r8`) leaf 0: `lt(C2.first, C1.last)` false → `memcpy(items[a..], C1)` (`k3`). -/
theorem B9057.leaf_2324_0 : LeafGoal B9057.plan B9057.plan.cuts[216]! (B9057.plan.leaves addr% B9057 + 0x2324)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, hlt1, h10⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r21, r22, r23, r25, r27, -⟩ := hr'
  have hlt2 : ltR Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 2 - qv m D g j 0 - 1) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF_vars cfg m mh 10 (by decide)] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .k3) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x246c := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 0) := (Rotate.reg_at hm' 10).trans (vF (by decide) r27)
  have g11 : m'.reg 11 = cpk m 0 := (Rotate.reg_at hm' 11).trans cpkS
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - qv m D g j 0)) := (Rotate.reg_at hm' 12).trans (vF (by decide) r22)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x246c := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', hS1, hS2⟩, hlt1, hlt2, fun x o hx => ?_, ?_⟩, hk''⟩
    · unfold cpyG; rw [if_neg (by omega)]
    · rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x22f0` (`r7`) leaf 0: `lt(C2.last, C1.first)` → `memcpy(items[a+(e-c)..], C1)` (`rv3`). -/
theorem B9057.leaf_22f0_0 : LeafGoal B9057.plan B9057.plan.cuts[215]! (B9057.plan.leaves addr% B9057 + 0x22f0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hS2, h10⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r23, r25, r27, -⟩ := hr'
  have hlt : ltR Ch (qv m D g j 4 - qv m D g j 0 - 1) 0 = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF_vars cfg m mh 10 (by decide)] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .rv3) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 20).trans (w24s (vF (by decide) r9) (by omega)),
      (Rotate.reg_at hm' 21).trans (w24s (vF (by decide) r19) (by omega)),
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1a98 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (qv m D g j 4 - qv m D g j 2)) :=
    (Rotate.reg_at hm' 10).trans (addIp (vF (by decide) r27) (w24s (vF (by decide) r9) (by omega)))
  have g11 : m'.reg 11 = cpk m 0 := (Rotate.reg_at hm' 11).trans cpkS
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - qv m D g j 0)) :=
    (Rotate.reg_at hm' 12).trans (w24s (vF (by decide) r19) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1a98 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, _, ⟨hinv, hI'', hC'', hS1, hS2⟩, hlt, fun x o hx => ?_, ?_⟩, hk''⟩
    · unfold cpyG; rw [if_neg (by omega)]
    · rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-! ## Stage 1 -/

/-- `B9057+0x1c70` (`rv1`) → `memcpy(cache[0..], B1)`: stage 1 done reversed (`merge_rot`). -/
theorem B9057.leaf_1c70_0 : LeafGoal B9057.plan B9057.plan.cuts[194]! (B9057.plan.leaves addr% B9057 + 0x1c70)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hlt, hrows⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r20, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .s1r) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x1c98 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m 0 := (Rotate.reg_at hm' 10).trans (qPtr392.trans cpk0)
  have g11 : m'.reg 11 = ip m (qv m D g j 1) := (Rotate.reg_at hm' 11).trans
    (w24v (by rw [Sym.eval_var, envF_vars cfg m mh 24 (by decide)]; exact r24) r22 (by decide) (by omega))
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - qv m D g j 1)) := (Rotate.reg_at hm' 12).trans r20
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1c98 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_⟩, hk''⟩
    have s0 := qrS hinv hj4 0 (by omega)
    have s1 := qrS hinv hj4 1 (by omega)
    have q0 : qr m D g j Gc 0 = row cfg.E Gc (qv m D g j 0) ::
        rowsAt cfg.E Gc (qv m D g j 0 + 1) (qv m D g j 1 - qv m D g j 0 - 1) :=
      C10553.rowsAt_head Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0) (by omega)
    have q1 : qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1 - 1) ++
        [row cfg.E Gc (qv m D g j 2 - 1)] := by
      rw [show qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) from rfl,
        C10553.rowsAt_last Gc (by omega), show qv m D g j 1 + (qv m D g j 2 - qv m D g j 1) - 1 = qv m D g j 2 - 1 by omega]
    have e1 : rowsAt cfg.E (cpyG Ch Gc 0 (qv m D g j 1) (qv m D g j 2 - qv m D g j 1)) 0
        (qv m D g j 2 - qv m D g j 0) = qr m D g j Gc 1 ++ qr m D g j Gc 0 := by
      rw [show qv m D g j 2 - qv m D g j 0 = (qv m D g j 2 - qv m D g j 1) + (qv m D g j 1 - qv m D g j 0) by omega,
        rowsAt_add, C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), C10553.rowsAt_cpyG_out _ _ (.inr (by omega)),
        Nat.zero_add, ← hrows, Nat.sub_self, Nat.add_zero]
    show MergeOf cfg.key _ _ _
    rw [e1, q0, q1]; rw [q0] at s0; rw [q1] at s1
    exact C10553.merge_rot s0 s1 hlt
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- Some contents of the cache (its bytes are present: `Common`). -/
theorem cacheAny9 {m mh : Machine} (h : Pre cfg m) (hc : Common cfg m mh) : ∃ Ch, CacheIs m mh Ch := by
  refine ⟨fun e o => (mh.mem (cbase m + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_⟩
  have hp : (mh.mem (cbase m + w (cfg.E * e + o))).isSome := by
    rw [cbase, add_w_add]; exact el_frame h hc (by simp only [cfg_fs, cfgE] at *; omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  simp only [hb, Option.getD_some]

/-- `B9057+0x1e98` (`k1`) → `memcpy(cache[b-a..], B1)`: stage 1 done in order (`merge_keep`). -/
theorem B9057.leaf_1e98_0 : LeafGoal B9057.plan B9057.plan.cuts[202]! (B9057.plan.leaves addr% B9057 + 0x1e98)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hlt1, hlt2, hrows⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r21, r22, r23, r25, r26, r27, -⟩ := hr'
  have s304 : (Sym.init 0 304 8).eval (envF cfg m mh) = w (qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .s1k) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans s304, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1ed0 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (0 + (qv m D g j 1 - qv m D g j 0)) :=
    (Rotate.reg_at hm' 10).trans (addCpk cpkS (vF (by decide) r21))
  rw [Nat.zero_add] at g10
  have g11 : m'.reg 11 = ip m (qv m D g j 1) := (Rotate.reg_at hm' 11).trans (vF (by decide) r9)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - qv m D g j 1)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS s304 (vF (by decide) r22) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1ed0 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_⟩, hk''⟩
    have s0 := qrS hinv hj4 0 (by omega)
    have s1 := qrS hinv hj4 1 (by omega)
    have q0 : qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0 - 1) ++
        [row cfg.E Gc (qv m D g j 1 - 1)] := by
      rw [show qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) from rfl,
        C10553.rowsAt_last Gc (by omega), show qv m D g j 0 + (qv m D g j 1 - qv m D g j 0) - 1 = qv m D g j 1 - 1 by omega]
    have q1 : qr m D g j Gc 1 = row cfg.E Gc (qv m D g j 1) ::
        rowsAt cfg.E Gc (qv m D g j 1 + 1) (qv m D g j 2 - qv m D g j 1 - 1) :=
      C10553.rowsAt_head Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1) (by omega)
    have e1 := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (qv m D g j 1 - qv m D g j 0) (qv m D g j 1)
      (qv m D g j 2 - qv m D g j 1)
    rw [Nat.zero_add, show qv m D g j 1 - qv m D g j 0 + (qv m D g j 2 - qv m D g j 1) = qv m D g j 2 - qv m D g j 0 by
      omega, hrows] at e1
    show MergeOf cfg.key _ _ _
    rw [e1, show rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) = qr m D g j Gc 1 from rfl, q0, q1]
    rw [q0] at s0; rw [q1] at s1
    exact C10553.merge_keep s0 s1 hlt2
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1fcc` (`rv2`) → `memcpy(cache[c-a..], B2)`: stage 2 done reversed (`merge_rot`). -/
theorem B9057.leaf_1fcc_0 : LeafGoal B9057.plan B9057.plan.cuts[206]! (B9057.plan.leaves addr% B9057 + 0x1fcc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt, hrows⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .s2) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x1fec := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0) := (Rotate.reg_at hm' 10).trans (vF (by decide) r22)
  have g11 : m'.reg 11 = ip m (qv m D g j 3) := (Rotate.reg_at hm' 11).trans
    (w24v (vF (by decide) r24) r27 (by decide) (by omega))
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - qv m D g j 3)) := (Rotate.reg_at hm' 12).trans (vF (by decide) r9)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1fec := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, ?_⟩, hk''⟩
    · show MergeOf cfg.key _ _ _
      rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact hS1
    · have s2 := qrS hinv hj4 2 (by omega)
      have s3 := qrS hinv hj4 3 (by omega)
      have q2 : qr m D g j Gc 2 = row cfg.E Gc (qv m D g j 2) ::
          rowsAt cfg.E Gc (qv m D g j 2 + 1) (qv m D g j 3 - qv m D g j 2 - 1) :=
        C10553.rowsAt_head Gc (a := qv m D g j 2) (n := qv m D g j 3 - qv m D g j 2) (by omega)
      have q3 : qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3 - 1) ++
          [row cfg.E Gc (qv m D g j 4 - 1)] := by
        rw [show qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) from rfl,
          C10553.rowsAt_last Gc (by omega), show qv m D g j 3 + (qv m D g j 4 - qv m D g j 3) - 1 = qv m D g j 4 - 1 by omega]
      have e1 : rowsAt cfg.E (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0) (qv m D g j 3) (qv m D g j 4 - qv m D g j 3))
          (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2) = qr m D g j Gc 3 ++ qr m D g j Gc 2 := by
        rw [show qv m D g j 4 - qv m D g j 2 = (qv m D g j 4 - qv m D g j 3) + (qv m D g j 3 - qv m D g j 2) by omega,
          rowsAt_add, C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), C10553.rowsAt_cpyG_out _ _ (.inr (by omega)),
          hrows, Nat.sub_self, Nat.add_zero]
      show MergeOf cfg.key _ _ _
      rw [e1, q2, q3]; rw [q2] at s2; rw [q3] at s3
      exact C10553.merge_rot s2 s3 hlt
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x2214` (`k2`) → `memcpy(cache[c-a+(d-c)..], B2)`: stage 2 done in order (`merge_keep`). -/
theorem B9057.leaf_2214_0 : LeafGoal B9057.plan B9057.plan.cuts[212]! (B9057.plan.leaves addr% B9057 + 0x2214)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl,
    ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt1, hlt2, hrows⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r20, r21, r22, r23, r25, r26, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have hk := qRegsRun hm' (by rfl) (C10553.regs_sub hr (L' := Qw.regs m g D j 0 0 0 .s2k) (by simp [Qw.regs]))
  have g1 : m'.reg 1 = w addr% B9057 + 0x2234 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0 + (qv m D g j 3 - qv m D g j 2)) :=
    (Rotate.reg_at hm' 10).trans (addCpk (vF (by decide) r22) (vF (by decide) r23))
  have g11 : m'.reg 11 = ip m (qv m D g j 3) := (Rotate.reg_at hm' 11).trans (vF (by decide) r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - qv m D g j 3)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vF (by decide) r25) (vF (by decide) r27) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x2234 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, ?_⟩, hk''⟩
    · show MergeOf cfg.key _ _ _
      rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact hS1
    · have s2 := qrS hinv hj4 2 (by omega)
      have s3 := qrS hinv hj4 3 (by omega)
      have q2 : qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2 - 1) ++
          [row cfg.E Gc (qv m D g j 3 - 1)] := by
        rw [show qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) from rfl,
          C10553.rowsAt_last Gc (by omega), show qv m D g j 2 + (qv m D g j 3 - qv m D g j 2) - 1 = qv m D g j 3 - 1 by omega]
      have q3 : qr m D g j Gc 3 = row cfg.E Gc (qv m D g j 3) ::
          rowsAt cfg.E Gc (qv m D g j 3 + 1) (qv m D g j 4 - qv m D g j 3 - 1) :=
        C10553.rowsAt_head Gc (a := qv m D g j 3) (n := qv m D g j 4 - qv m D g j 3) (by omega)
      have e1 := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (qv m D g j 3 - qv m D g j 2)
        (qv m D g j 3) (qv m D g j 4 - qv m D g j 3)
      rw [show qv m D g j 3 - qv m D g j 2 + (qv m D g j 4 - qv m D g j 3) = qv m D g j 4 - qv m D g j 2 by omega,
        hrows] at e1
      show MergeOf cfg.key _ _ _
      rw [e1, show rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) = qr m D g j Gc 3 from rfl, q2, q3]
      rw [q2] at s2; rw [q3] at s3
      exact C10553.merge_keep s2 s3 hlt2
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1e14` (`r3`) leaf 0: `lt(A2.first, B1.last)` → `memcpy(cache[0..], A1)` (`k1`). -/
theorem B9057.leaf_1e14_0 : LeafGoal B9057.plan B9057.plan.cuts[200]! (B9057.plan.leaves addr% B9057 + 0x1e14)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, hlt2, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨Ch, hC⟩ := cacheAny9 hpre hcom
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r20, r21, r22, r23, r25, r27, -⟩ := hr'
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (24 * qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have e21 := w24s (subS (vF (by decide) r22) s336 (by omega) (by omega)) (by omega)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .k1) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 19).trans s376, (Rotate.reg_at hm' 21).trans e21,
      (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans s336, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1e98 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m 0 := (Rotate.reg_at hm' 10).trans cpkS
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := (Rotate.reg_at hm' 11).trans s384
  have g12 : m'.reg 12 = w (24 * (qv m D g j 1 - qv m D g j 0)) := (Rotate.reg_at hm' 12).trans e21
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1e98 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt1, hlt2, ?_⟩, hk''⟩
    rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1e50` (`r4`) leaf 3: `lt(A2.first, B1.last)` → `memcpy(cache[0..], A1)` (`k1`). -/
theorem B9057.leaf_1e50_3 : LeafGoal B9057.plan B9057.plan.cuts[201]! (B9057.plan.leaves addr% B9057 + 0x1e50)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hlt1, hlt2, hlt3, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨Ch, hC⟩ := cacheAny9 hpre hcom
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r25, r27, -⟩ := hr'
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have e21 := w24s (subS (vF (by decide) r22) s336 (by omega) (by omega)) (by omega)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .k1) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 21).trans e21,
      (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans s336, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1e98 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m 0 := (Rotate.reg_at hm' 10).trans cpkS
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := (Rotate.reg_at hm' 11).trans s384
  have g12 : m'.reg 12 = w (24 * (qv m D g j 1 - qv m D g j 0)) := (Rotate.reg_at hm' 12).trans e21
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1e98 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt1, hlt2, ?_⟩, hk''⟩
    rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1f74` (`r5`) leaf 1: `lt(B2.last, A2.first)` → `memcpy(cache[c-a+(e-d)..], A2)` (`rv2`). -/
theorem B9057.leaf_1f74_1 : LeafGoal B9057.plan B9057.plan.cuts[205]! (B9057.plan.leaves addr% B9057 + 0x1f74)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 4 - 1) (qv m D g j 2) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF_vars cfg m mh 10 (by decide)] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have eca := subS (vF (m := m) (by decide) r18) (vF (by decide) r26) (by omega) (by omega)
  have eed := w24s (subS (vF (m := m) (by decide) r25) (vF (by decide) r27) (by omega) (by omega)) (by omega)
  have e22 := addCpk cpkS (w24s eca (by omega))
  rw [Nat.zero_add] at e22
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .rv2) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans eed, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans eca,
      (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans e22, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26,
      (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1fcc := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0 + (qv m D g j 4 - qv m D g j 3)) :=
    (Rotate.reg_at hm' 10).trans (addCpk e22 eed)
  have g11 : m'.reg 11 = ip m (qv m D g j 2) := (Rotate.reg_at hm' 11).trans (vF (by decide) r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 3 - qv m D g j 2)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vF (by decide) r27) (vF (by decide) r18) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1fcc := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, hlt, ?_⟩, hk''⟩
    · show MergeOf cfg.key _ _ _
      rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact hS1
    · rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x2030` (`r6`) leaf 0: not `lt(B2.first, A2.last)` → `memcpy(cache[c-a..], A2)` (`k2`). -/
theorem B9057.leaf_2030_0 : LeafGoal B9057.plan B9057.plan.cuts[208]! (B9057.plan.leaves addr% B9057 + 0x2030)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hlt1, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r21, r25, r26, r27, -⟩ := hr'
  have hlt2 : ltR Gc (qv m D g j 3) (qv m D g j 3 - 1) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF_vars cfg m mh 10 (by decide)] using hc _ List.mem_cons_self)
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = ip m (qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have e22 := addCpk cpkS (w24s (vF (m := m) (by decide) r19) (by omega))
  rw [Nat.zero_add] at e22
  have e23 := w24s (subS (vF (m := m) (by decide) r27) (vF (by decide) r18) (by omega) (by omega)) (by omega)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .k2) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans s376,
      (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans e22, (Rotate.reg_at hm' 23).trans e23,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x2214 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0) := (Rotate.reg_at hm' 10).trans e22
  have g11 : m'.reg 11 = ip m (qv m D g j 2) := (Rotate.reg_at hm' 11).trans s376
  have g12 : m'.reg 12 = w (24 * (qv m D g j 3 - qv m D g j 2)) := (Rotate.reg_at hm' 12).trans e23
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x2214 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, ?_, hlt1, hlt2, ?_⟩, hk''⟩
    · show MergeOf cfg.key _ _ _
      rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact hS1
    · rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x1c08` (`r1`) leaf 1: `lt(B1.last, A1.first)` → `memcpy(cache[c-b..], A1)` (`rv1`); the run
stores `s5`, `s7` and `&items[a]` (slots 360, 368, 384). -/
theorem B9057.leaf_1c08_1 : LeafGoal B9057.plan B9057.plan.cuts[193]! (B9057.plan.leaves addr% B9057 + 0x1c08)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, h10⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 2 - 1) (qv m D g j 0) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF_vars cfg m mh 10 (by decide)] using hc _ List.mem_cons_self)
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hcom' := hst.1
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC'⟩ := cacheAny9 hpre hcom'
  have f360 := lvU64Val hm' (by decide) (off := 360) rfl (by decide) (vF (by decide) r21)
  have f368 := lvU64Val hm' (by decide) (off := 368) rfl (by decide) (vF (by decide) r23)
  have f384 := lvU64Val hm' (by decide) (off := 384) rfl (by decide) (vF (by decide) r9)
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .rv1) :=
    C10553.slots_sub (SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      (show SlotsAre m' (frame cfg m) [(360, w (qs7 m D g j)), (368, qfl m D g j), (384, ip m (qv m D g j 0))] from
        ⟨f360, f368, f384, trivial⟩))
      (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have ecb := subS (vF (m := m) (by decide) r18) (vF (by decide) r22) (by omega) (by omega)
  have e20 := w24s ecb (by omega)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .rv1) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 20).trans e20, (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1c70 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (0 + (qv m D g j 2 - qv m D g j 1)) := (Rotate.reg_at hm' 10).trans (addCpk cpkS e20)
  rw [Nat.zero_add] at g10
  have g11 : m'.reg 11 = ip m (qv m D g j 0) := (Rotate.reg_at hm' 11).trans (vF (by decide) r9)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 1 - qv m D g j 0)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vF (by decide) r22) (vF (by decide) r26) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1c70 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, hlt, ?_⟩, hk''⟩
    rw [C10553.rowsAt_cpyG_in _ _ (Nat.le_refl _) (by omega), Nat.sub_self, Nat.add_zero]
  · have q25 : m''.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := C10553.regsAre_get hk'' (by simp [Qw.regs])
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-! ## The merges' last element and the rest of the other run by `memcpy` -/

section
variable {m : Machine} {g D j : Nat} {Gc Ch : Nat → Nat → Byte} {ai bi : Nat}

/-- `B1` used up: the rest of `A1` copied after the merged prefix finishes stage 1. -/
theorem doneB1 (hM : M1 m D g j Gc Ch ai bi) (hbi : bi = qv m D g j 2 - qv m D g j 1)
    (hab : qv m D g j 0 ≤ qv m D g j 1) (hbc : qv m D g j 1 ≤ qv m D g j 2) {d s n : Nat}
    (hd : d = ai + bi) (hs : s = qv m D g j 0 + ai) (hn : n = qv m D g j 1 - qv m D g j 0 - ai) :
    St1 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 0 + ai)
    (qv m D g j 1 - qv m D g j 0 - ai)
  rw [Nat.zero_add, show ai + bi + (qv m D g j 1 - qv m D g j 0 - ai) = qv m D g j 2 - qv m D g j 0 by omega] at e
  have hA : (qr m D g j Gc 0).drop ai =
      rowsAt cfg.E Gc (qv m D g j 0 + ai) (qv m D g j 1 - qv m D g j 0 - ai) := C10553.drop_rowsAt _ _ _ _
  have hB : (qr m D g j Gc 1).drop bi = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1)).drop bi = []
    rw [C10553.drop_rowsAt, show qv m D g j 2 - qv m D g j 1 - bi = 0 by omega]; rfl
  have := MergeInPlace.inv_done hI (.inr hB)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ 0 (qv m D g j 2 - qv m D g j 0))
  rw [e]; exact this

/-- `A1` used up: the rest of `B1` copied after the merged prefix finishes stage 1. -/
theorem doneA1 (hM : M1 m D g j Gc Ch ai bi) (hai : ai = qv m D g j 1 - qv m D g j 0)
    (hab : qv m D g j 0 ≤ qv m D g j 1) (hbc : qv m D g j 1 ≤ qv m D g j 2) {d s n : Nat}
    (hd : d = ai + bi) (hs : s = qv m D g j 1 + bi) (hn : n = qv m D g j 2 - qv m D g j 1 - bi) :
    St1 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 1 + bi)
    (qv m D g j 2 - qv m D g j 1 - bi)
  rw [Nat.zero_add, show ai + bi + (qv m D g j 2 - qv m D g j 1 - bi) = qv m D g j 2 - qv m D g j 0 by omega] at e
  have hA : (qr m D g j Gc 0).drop ai = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0)).drop ai = []
    rw [C10553.drop_rowsAt, show qv m D g j 1 - qv m D g j 0 - ai = 0 by omega]; rfl
  have hB : (qr m D g j Gc 1).drop bi =
      rowsAt cfg.E Gc (qv m D g j 1 + bi) (qv m D g j 2 - qv m D g j 1 - bi) := C10553.drop_rowsAt _ _ _ _
  have := MergeInPlace.inv_done hI (.inl hA)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ 0 (qv m D g j 2 - qv m D g j 0))
  rw [e]; exact this

/-- Stage 1's step taking `A1[ai]` into `cache[ai+bi]`. -/
theorem takeA1 (hM : M1 m D g j Gc Ch ai bi) (ha : ai < qv m D g j 1 - qv m D g j 0)
    (hb : bi < qv m D g j 2 - qv m D g j 1)
    (hlt : ltR Gc (qv m D g j 1 + bi) (qv m D g j 0 + ai) = false) :
    M1 m D g j Gc (cpyG Ch Gc (ai + bi) (qv m D g j 0 + ai) 1) (ai + 1) bi := by
  obtain ⟨hI, -, -⟩ := hM
  have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0)
    (k := ai) (by omega)
  have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1)
    (k := bi) (by omega)
  have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 0 + ai)
  rw [Nat.zero_add] at hR
  refine ⟨?_, by omega, by omega⟩
  show Inv _ _ _ (rowsAt cfg.E _ 0 (ai + 1 + bi)) _ _
  rw [show ai + 1 + bi = ai + bi + 1 by omega, hR]
  have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi))
      (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 1 + bi) :: (qr m D g j Gc 1).drop (bi + 1)) := by
    rw [← dA, ← dB]; exact hI
  have := C10553.inv_takeA hI' hlt
  rw [show (row cfg.E Gc (qv m D g j 1 + bi) :: (qr m D g j Gc 1).drop (bi + 1)) =
    (qr m D g j Gc 1).drop bi from dB.symm] at this
  exact this

/-- Stage 1's step taking `B1[bi]` into `cache[ai+bi]`. -/
theorem takeB1 (hM : M1 m D g j Gc Ch ai bi) (ha : ai < qv m D g j 1 - qv m D g j 0)
    (hb : bi < qv m D g j 2 - qv m D g j 1)
    (hlt : ltR Gc (qv m D g j 1 + bi) (qv m D g j 0 + ai) = true) :
    M1 m D g j Gc (cpyG Ch Gc (ai + bi) (qv m D g j 1 + bi) 1) ai (bi + 1) := by
  obtain ⟨hI, -, -⟩ := hM
  have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 0) (n := qv m D g j 1 - qv m D g j 0)
    (k := ai) (by omega)
  have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 1) (n := qv m D g j 2 - qv m D g j 1)
    (k := bi) (by omega)
  have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc 0 (ai + bi) (qv m D g j 1 + bi)
  rw [Nat.zero_add] at hR
  refine ⟨?_, by omega, by omega⟩
  show Inv _ _ _ (rowsAt cfg.E _ 0 (ai + (bi + 1))) _ _
  rw [show ai + (bi + 1) = ai + bi + 1 by omega, hR]
  have hI' : Inv cfg.key (qr m D g j Gc 0) (qr m D g j Gc 1) (rowsAt cfg.E Ch 0 (ai + bi))
      (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 1 + bi) :: (qr m D g j Gc 1).drop (bi + 1)) := by
    rw [← dA, ← dB]; exact hI
  have := C10553.inv_takeB hI' hlt
  rw [show (row cfg.E Gc (qv m D g j 0 + ai) :: (qr m D g j Gc 0).drop (ai + 1)) =
    (qr m D g j Gc 0).drop ai from dA.symm] at this
  exact this

end

theorem vEl {m mh : Machine} {r0 r1 rd r : Nat} {v : Word} (_hr32 : r < 32) (h : mh.reg (Fin.ofNat 32 r) = v) :
    (Sym.var r).eval (envEl r0 r1 rd m mh) = v := by
  simp only [Sym.eval_var, envEl, entryEnv]; exact h

/-- `R2 + 24` of an element copy's state: the next cache element. -/
theorem el_next {m mh : Machine} {r0 r1 rd k : Nat} (h : mh.reg (Fin.ofNat 32 rd) = cpk m k) :
    (Sym.ptr 2 24).eval (envEl r0 r1 rd m mh) = cpk m (k + 1) := by
  rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
  rw [h, show BitVec.ofInt 64 24 = w 24 from rfl, ← cpk_add (n := 1)]

theorem el_nextI {m mh : Machine} {r0 r1 rd k : Nat} (h : mh.reg (Fin.ofNat 32 rd) = ip m k) :
    (Sym.ptr 2 24).eval (envEl r0 r1 rd m mh) = ip m (k + 1) := by
  rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
  rw [h, show BitVec.ofInt 64 24 = w 24 from rfl, ← ip_add (n := 1)]

/-- `B9057+0x1d8c` (`m1r`) leaf 1: `A1[ai]` taken, `A1` used up → `memcpy(cache[..], rest of B1)` (`s1m`). -/
theorem B9057.leaf_1d8c_1 : LeafGoal B9057.plan B9057.plan.cuts[199]! (B9057.plan.leaves addr% B9057 + 0x1d8c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, ha, hb, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 1 + bi + t) (qv m D g j 0 + ai) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : qv m D g j 0 + ai + 1 = qv m D g j 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r26, r22] at hc1
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Gc (qv m D g j 0 + ai) o) := by
    intro o ho; rw [r21, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := ai + (bi + t)) (by omega) (by rw [r19, Nat.add_assoc]) hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeA1 hM ha hb (by rw [← Nat.add_assoc]; exact hlt)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .s1m) := ⟨(Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1f00 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (ai + (bi + t) + 1) := (Rotate.reg_at hm' 10).trans (el_next (by rw [r19, Nat.add_assoc]))
  have g11 : m'.reg 11 = ip m (qv m D g j 1 + bi + t) := (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 0) rfl).trans r20)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - (qv m D g j 1 + bi) - t)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vEl (by decide) r23) (vEl (by decide) r24) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1f00 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, doneA1 (bi := bi + t) hM' (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)⟩, hk''⟩
  · unfold bQ prRR prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-- `B9057+0x1d8c` (`m1r`) leaf 3: `B1[bi+t]` taken, `B1` used up → `memcpy(cache[..], rest of A1)` (`s1m`). -/
theorem B9057.leaf_1d8c_3 : LeafGoal B9057.plan B9057.plan.cuts[199]! (B9057.plan.leaves addr% B9057 + 0x1d8c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hM, ha, hb, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 1 + bi + t) (qv m D g j 0 + ai) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : qv m D g j 2 - (qv m D g j 1 + bi) = t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r23, r24] at hc1
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 20) + w o) = some (Gc (qv m D g j 1 + (bi + t)) o) := by
    intro o ho; rw [r20, ip, add_w_add, ← Nat.add_assoc]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := ai + (bi + t)) (by omega) (by rw [r19, Nat.add_assoc]) hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeB1 hM ha hb (by rw [← Nat.add_assoc]; exact hlt)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .s1m) := ⟨(Rotate.reg_at hm' 27).trans r27, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x1f00 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (ai + (bi + t) + 1) := (Rotate.reg_at hm' 10).trans (el_next (by rw [r19, Nat.add_assoc]))
  have g11 : m'.reg 11 = ip m (qv m D g j 0 + ai) := (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 1) rfl).trans r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 1 - (qv m D g j 0 + ai))) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vEl (by decide) r22) (vEl (by decide) r26) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x1f00 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, doneB1 (bi := bi + t + 1) hM' (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)⟩, hk''⟩
  · unfold bQ prRR prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-! ## Stages 2 and 3: the merge steps and the last copies -/

section
variable {m : Machine} {g D j : Nat} {Gc Ch Gm : Nat → Nat → Byte} {ai bi : Nat}

/-- Stage 1's result kept by copies into the cache's second half. -/
theorem st1_keep {Gs : Nat → Nat → Byte} {d s n : Nat} (h : St1 m D g j Gc Ch)
    (hd : qv m D g j 2 - qv m D g j 0 ≤ d) : St1 m D g j Gc (cpyG Ch Gs d s n) := by
  show MergeOf cfg.key _ _ _
  rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h

theorem takeA2 (hM : M2 m D g j Gc Ch ai bi) (ha : ai < qv m D g j 3 - qv m D g j 2)
    (hb : bi < qv m D g j 4 - qv m D g j 3)
    (hlt : ltR Gc (qv m D g j 3 + bi) (qv m D g j 2 + ai) = false) :
    M2 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi)) (qv m D g j 2 + ai) 1) (ai + 1) bi := by
  obtain ⟨hI, -, -⟩ := hM
  have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 2) (n := qv m D g j 3 - qv m D g j 2)
    (k := ai) (by omega)
  have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 3) (n := qv m D g j 4 - qv m D g j 3)
    (k := bi) (by omega)
  have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi) (qv m D g j 2 + ai)
  refine ⟨?_, by omega, by omega⟩
  show Inv _ _ _ (rowsAt cfg.E _ _ (ai + 1 + bi)) _ _
  rw [show ai + 1 + bi = ai + bi + 1 by omega, hR]
  have hI' : Inv cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3) (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (ai + bi))
      (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 3 + bi) :: (qr m D g j Gc 3).drop (bi + 1)) := by
    rw [← dA, ← dB]; exact hI
  have := C10553.inv_takeA hI' hlt
  rw [show (row cfg.E Gc (qv m D g j 3 + bi) :: (qr m D g j Gc 3).drop (bi + 1)) =
    (qr m D g j Gc 3).drop bi from dB.symm] at this
  exact this

theorem takeB2 (hM : M2 m D g j Gc Ch ai bi) (ha : ai < qv m D g j 3 - qv m D g j 2)
    (hb : bi < qv m D g j 4 - qv m D g j 3)
    (hlt : ltR Gc (qv m D g j 3 + bi) (qv m D g j 2 + ai) = true) :
    M2 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi)) (qv m D g j 3 + bi) 1) ai (bi + 1) := by
  obtain ⟨hI, -, -⟩ := hM
  have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 2) (n := qv m D g j 3 - qv m D g j 2)
    (k := ai) (by omega)
  have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 3) (n := qv m D g j 4 - qv m D g j 3)
    (k := bi) (by omega)
  have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi) (qv m D g j 3 + bi)
  refine ⟨?_, by omega, by omega⟩
  show Inv _ _ _ (rowsAt cfg.E _ _ (ai + (bi + 1))) _ _
  rw [show ai + (bi + 1) = ai + bi + 1 by omega, hR]
  have hI' : Inv cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3) (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (ai + bi))
      (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1))
      (row cfg.E Gc (qv m D g j 3 + bi) :: (qr m D g j Gc 3).drop (bi + 1)) := by
    rw [← dA, ← dB]; exact hI
  have := C10553.inv_takeB hI' hlt
  rw [show (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1)) =
    (qr m D g j Gc 2).drop ai from dA.symm] at this
  exact this

theorem doneA2 (hM : M2 m D g j Gc Ch ai bi) (hai : ai = qv m D g j 3 - qv m D g j 2)
    (hcd : qv m D g j 2 ≤ qv m D g j 3) (hde : qv m D g j 3 ≤ qv m D g j 4) {d s n : Nat}
    (hd : d = qv m D g j 2 - qv m D g j 0 + (ai + bi)) (hs : s = qv m D g j 3 + bi)
    (hn : n = qv m D g j 4 - qv m D g j 3 - bi) : St2 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi) (qv m D g j 3 + bi)
    (qv m D g j 4 - qv m D g j 3 - bi)
  rw [show ai + bi + (qv m D g j 4 - qv m D g j 3 - bi) = qv m D g j 4 - qv m D g j 2 by omega] at e
  have hA : (qr m D g j Gc 2).drop ai = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2)).drop ai = []
    rw [C10553.drop_rowsAt, show qv m D g j 3 - qv m D g j 2 - ai = 0 by omega]; rfl
  have hB : (qr m D g j Gc 3).drop bi =
      rowsAt cfg.E Gc (qv m D g j 3 + bi) (qv m D g j 4 - qv m D g j 3 - bi) := C10553.drop_rowsAt _ _ _ _
  have := MergeInPlace.inv_done hI (.inl hA)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ _ (qv m D g j 4 - qv m D g j 2))
  rw [e]; exact this

theorem doneB2 (hM : M2 m D g j Gc Ch ai bi) (hbi : bi = qv m D g j 4 - qv m D g j 3)
    (hcd : qv m D g j 2 ≤ qv m D g j 3) (hde : qv m D g j 3 ≤ qv m D g j 4) {d s n : Nat}
    (hd : d = qv m D g j 2 - qv m D g j 0 + (ai + bi)) (hs : s = qv m D g j 2 + ai)
    (hn : n = qv m D g j 3 - qv m D g j 2 - ai) : St2 m D g j Gc (cpyG Ch Gc d s n) := by
  subst hd hs hn
  obtain ⟨hI, h1, h2⟩ := hM
  have e := C10553.rowsAt_cpy_app (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi) (qv m D g j 2 + ai)
    (qv m D g j 3 - qv m D g j 2 - ai)
  rw [show ai + bi + (qv m D g j 3 - qv m D g j 2 - ai) = qv m D g j 4 - qv m D g j 2 by omega] at e
  have hA : (qr m D g j Gc 2).drop ai =
      rowsAt cfg.E Gc (qv m D g j 2 + ai) (qv m D g j 3 - qv m D g j 2 - ai) := C10553.drop_rowsAt _ _ _ _
  have hB : (qr m D g j Gc 3).drop bi = [] := by
    show (rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3)).drop bi = []
    rw [C10553.drop_rowsAt, show qv m D g j 4 - qv m D g j 3 - bi = 0 by omega]; rfl
  have := MergeInPlace.inv_done hI (.inr hB)
  rw [hA, hB, List.append_nil] at this
  show MergeOf _ _ _ (rowsAt cfg.E _ _ (qv m D g j 4 - qv m D g j 2))
  rw [e]; exact this

theorem qC1_drop (h : ai < qv m D g j 2 - qv m D g j 0) :
    (qC1 m D g j Ch).drop ai = row cfg.E Ch ai :: (qC1 m D g j Ch).drop (ai + 1) := by
  show (rowsAt cfg.E Ch 0 _).drop ai = row cfg.E Ch ai :: (rowsAt cfg.E Ch 0 _).drop (ai + 1)
  rw [C10553.drop_rowsAt_cons _ h, Nat.zero_add]

theorem qC2_drop (h : bi < qv m D g j 4 - qv m D g j 2) :
    (qC2 m D g j Ch).drop bi = row cfg.E Ch (qv m D g j 2 - qv m D g j 0 + bi) :: (qC2 m D g j Ch).drop (bi + 1) :=
  C10553.drop_rowsAt_cons _ h

theorem takeA3 (hM : M3 m D g j Gc Ch Gm ai bi) (ha : ai < qv m D g j 2 - qv m D g j 0)
    (hb : bi < qv m D g j 4 - qv m D g j 2)
    (hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + bi) ai = false) :
    M3 m D g j Gc Ch (cpyG Gm Ch (qv m D g j 0 + (ai + bi)) ai 1) (ai + 1) bi := by
  obtain ⟨hout, hI, -, -⟩ := hM
  refine ⟨fun x o hx => ?_, ?_, by omega, by omega⟩
  · unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
  · have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Gm Ch (qv m D g j 0) (ai + bi) ai
    show Inv _ _ _ (rowsAt cfg.E _ _ (ai + 1 + bi)) _ _
    rw [show ai + 1 + bi = ai + bi + 1 by omega, hR]
    rw [qC1_drop ha, qC2_drop hb] at hI
    have := C10553.inv_takeA hI hlt
    rw [← qC2_drop hb] at this
    exact this

theorem takeB3 (hM : M3 m D g j Gc Ch Gm ai bi) (ha : ai < qv m D g j 2 - qv m D g j 0)
    (hb : bi < qv m D g j 4 - qv m D g j 2)
    (hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + bi) ai = true) :
    M3 m D g j Gc Ch (cpyG Gm Ch (qv m D g j 0 + (ai + bi)) (qv m D g j 2 - qv m D g j 0 + bi) 1) ai (bi + 1) := by
  obtain ⟨hout, hI, -, -⟩ := hM
  refine ⟨fun x o hx => ?_, ?_, by omega, by omega⟩
  · unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
  · have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Gm Ch (qv m D g j 0) (ai + bi) (qv m D g j 2 - qv m D g j 0 + bi)
    show Inv _ _ _ (rowsAt cfg.E _ _ (ai + (bi + 1))) _ _
    rw [show ai + (bi + 1) = ai + bi + 1 by omega, hR]
    rw [qC1_drop ha, qC2_drop hb] at hI
    have := C10553.inv_takeB hI hlt
    rw [← qC1_drop ha] at this
    exact this

/-- Stage 3 done (`C1` used up, the rest of `C2` copied): the quad merged. -/
theorem done3A (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc) (h1 : St1 m D g j Gc Ch) (h2 : St2 m D g j Gc Ch)
    (hM : M3 m D g j Gc Ch Gm ai bi) (hend : ai = qv m D g j 2 - qv m D g j 0) {d s n : Nat}
    (hd : d = qv m D g j 0 + (ai + bi)) (hs : s = qv m D g j 2 - qv m D g j 0 + bi)
    (hn : n = qv m D g j 4 - qv m D g j 0 - (ai + bi)) :
    QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) (cpyG Gm Ch d s n) := by
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨hout, hI, ha, hb⟩ := hM
  subst hd hs hn
  refine quad_done9 hlv hq hj hinv (fun x o hx => ?_) h1 h2 ?_
  · unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
  · have e := C10553.rowsAt_cpy_app (E := cfg.E) Gm Ch (qv m D g j 0) (ai + bi) (qv m D g j 2 - qv m D g j 0 + bi)
      (qv m D g j 4 - qv m D g j 0 - (ai + bi))
    rw [show ai + bi + (qv m D g j 4 - qv m D g j 0 - (ai + bi)) = qv m D g j 4 - qv m D g j 0 by omega] at e
    rw [e]
    have hA : (qC1 m D g j Ch).drop ai = [] := by
      show (rowsAt cfg.E Ch 0 (qv m D g j 2 - qv m D g j 0)).drop ai = []
      rw [C10553.drop_rowsAt, show qv m D g j 2 - qv m D g j 0 - ai = 0 by omega]; rfl
    have hB : (qC2 m D g j Ch).drop bi = rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0 + bi)
        (qv m D g j 4 - qv m D g j 0 - (ai + bi)) := by
      rw [show qv m D g j 4 - qv m D g j 0 - (ai + bi) = qv m D g j 4 - qv m D g j 2 - bi by omega]
      exact C10553.drop_rowsAt _ _ _ _
    have := MergeInPlace.inv_done hI (.inl hA)
    rw [hA, hB, List.append_nil] at this; exact this

/-- Stage 3 done (`C2` used up, the rest of `C1` copied): the quad merged. -/
theorem done3B (hlv : LvOk m g D) (hq : QwOk m g D) (hj : 4 * j * g < D)
    (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc) (h1 : St1 m D g j Gc Ch) (h2 : St2 m D g j Gc Ch)
    (hM : M3 m D g j Gc Ch Gm ai bi) (hend : bi = qv m D g j 4 - qv m D g j 2) {d s n : Nat}
    (hd : d = qv m D g j 0 + (ai + bi)) (hs : ai = s)
    (hn : n = qv m D g j 4 - qv m D g j 0 - (ai + bi)) :
    QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) (cpyG Gm Ch d s n) := by
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  obtain ⟨hout, hI, ha, hb⟩ := hM
  subst hd hn hs
  refine quad_done9 hlv hq hj hinv (fun x o hx => ?_) h1 h2 ?_
  · unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
  · have e := C10553.rowsAt_cpy_app (E := cfg.E) Gm Ch (qv m D g j 0) (ai + bi) ai
      (qv m D g j 4 - qv m D g j 0 - (ai + bi))
    rw [show ai + bi + (qv m D g j 4 - qv m D g j 0 - (ai + bi)) = qv m D g j 4 - qv m D g j 0 by omega] at e
    rw [e]
    have hA : (qC1 m D g j Ch).drop ai = rowsAt cfg.E Ch ai (qv m D g j 4 - qv m D g j 0 - (ai + bi)) := by
      rw [show qv m D g j 4 - qv m D g j 0 - (ai + bi) = qv m D g j 2 - qv m D g j 0 - ai by omega]
      show (rowsAt cfg.E Ch 0 _).drop ai = _
      rw [C10553.drop_rowsAt, Nat.zero_add]
    have hB : (qC2 m D g j Ch).drop bi = [] := by
      show (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (qv m D g j 4 - qv m D g j 2)).drop bi = []
      rw [C10553.drop_rowsAt, show qv m D g j 4 - qv m D g j 2 - bi = 0 by omega]; rfl
    have := MergeInPlace.inv_done hI (.inr hB)
    rw [hA, hB, List.append_nil] at this; exact this

end

/-- `x + (neg t - 1) = 0`: `x = t + 1`. -/
theorem negEnd {x t : Nat} (hx : x < 2 ^ 60) (ht : t < 2 ^ 60)
    (h : (w x + (C10553.neg t + 18446744073709551615#64) == 0#64) = true) : x = t + 1 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [w, C10553.neg] at this
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  have e : (18446744073709551615#64).toNat = 2 ^ 64 - 1 := rfl
  rw [e] at this
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
  omega

theorem addNeg {env : Env} {x y : Sym} {a t : Nat} (hx : x.eval env = w a) (hy : y.eval env = C10553.neg t)
    (ht : t ≤ a) (ha : a < 2 ^ 64) : (Sym.bin .add x y).eval env = w (a - t) := by
  simp only [Sym.eval_bin, BinOp.eval, hx, hy, C10553.neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega

theorem elSlot {m mh : Machine} {r0 r1 rd : Nat} {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L)
    {off : Nat} {v : Word} (hin : (off, v) ∈ L) : (Sym.init 3 off 8).eval (envEl r0 r1 rd m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

/-- `B9057+0x2148` (`m2r`) leaf 1: `A2[ai]` taken, `A2` used up → `memcpy(cache[..], rest of B2)` (`s2m`). -/
theorem B9057.leaf_2148_1 : LeafGoal B9057.plan B9057.plan.cuts[211]! (B9057.plan.leaves addr% B9057 + 0x2148)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 3 + bi + t) (qv m D g j 2 + ai) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : qv m D g j 2 + ai + 1 = qv m D g j 3 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r18, r27] at hc1
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 22) + w o) = some (Gc (qv m D g j 2 + ai) o) := by
    intro o ho; rw [r22, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 2 - qv m D g j 0 + (ai + (bi + t))) (by omega) (by rw [r20, Nat.add_assoc ai]) hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeA2 hM ha hb (by rw [← Nat.add_assoc]; exact hlt)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .s2m) :=
    ⟨(Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans (elSlot hsl (by simp [Qw.slots])), trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x227c := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0 + (ai + (bi + t)) + 1) :=
    (Rotate.reg_at hm' 10).trans (el_next (by rw [r20, Nat.add_assoc ai]))
  have g11 : m'.reg 11 = ip m (qv m D g j 3 + bi + t) := (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 0) rfl).trans r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - (qv m D g j 3 + bi) - t)) :=
    (Rotate.reg_at hm' 12).trans (w24s (addNeg (vEl (by decide) r24) (vEl (by decide) r9) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x227c := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, st1_keep (st1_keep hS1 (by omega)) (by omega),
        doneA2 (bi := bi + t) hM' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩, hk''⟩
  · unfold bQ prRN prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-- `B9057+0x2148` (`m2r`) leaf 3: `B2[bi+t]` taken, `B2` used up → `memcpy(cache[..], rest of A2)` (`s2m`). -/
theorem B9057.leaf_2148_3 : LeafGoal B9057.plan B9057.plan.cuts[211]! (B9057.plan.leaves addr% B9057 + 0x2148)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, hS1, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 3 + bi + t) (qv m D g j 2 + ai) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : qv m D g j 4 - (qv m D g j 3 + bi) = t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r24, r9] at hc1
    exact negEnd (by omega) (by omega) hc1
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Gc (qv m D g j 3 + (bi + t)) o) := by
    intro o ho; rw [r21, ip, add_w_add, ← Nat.add_assoc]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 2 - qv m D g j 0 + (ai + (bi + t))) (by omega) (by rw [r20, Nat.add_assoc ai]) hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeB2 hM ha hb (by rw [← Nat.add_assoc]; exact hlt)
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .s2m) :=
    ⟨(Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans (elSlot hsl (by simp [Qw.slots])), trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x227c := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0 + (ai + (bi + t)) + 1) :=
    (Rotate.reg_at hm' 10).trans (el_next (by rw [r20, Nat.add_assoc ai]))
  have g11 : m'.reg 11 = ip m (qv m D g j 2 + ai) := (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 1) rfl).trans r22)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 3 - (qv m D g j 2 + ai))) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vEl (by decide) r27) (vEl (by decide) r18) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x227c := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, _, ⟨⟨hinv, hI''⟩, hC''⟩, st1_keep (st1_keep hS1 (by omega)) (by omega),
        doneB2 (bi := bi + t + 1) hM' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩, hk''⟩
  · unfold bQ prRN prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-! ## Stage 3: one element from the cache into the items -/

theorem addLitS {env : Env} {x : Sym} {a k : Nat} (hx : x.eval env = w a) (_h : a + k < 2 ^ 64) :
    (Sym.bin .add x (.lit k)).eval env = w (a + k) := by
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hx]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega

theorem addWS {env : Env} {x y : Sym} {a b : Nat} (hx : x.eval env = w a) (hy : y.eval env = w b)
    (_h : a + b < 2 ^ 64) : (Sym.bin .add x y).eval env = w (a + b) := by
  simp only [Sym.eval_bin, BinOp.eval, hx, hy]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega

theorem el_next0 {m mh : Machine} {r0 r1 rd k : Nat} (h : mh.reg (Fin.ofNat 32 r0) = cpk m k) :
    (Sym.ptr 0 24).eval (envEl r0 r1 rd m mh) = cpk m (k + 1) := by
  rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_zero]
  rw [h, show BitVec.ofInt 64 24 = w 24 from rfl, ← cpk_add (n := 1)]

/-- `B9057+0x23e4` (`m3r`) leaf 0: `C1[ai]` copied into the items, `C1` not used up (`m3o`). -/
theorem B9057.leaf_23e4_0 : LeafGoal B9057.plan B9057.plan.cuts[219]! (B9057.plan.leaves addr% B9057 + 0x23e4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) ai = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : ai + 1 ≠ qv m D g j 2 - qv m D g j 0 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r18, r19] at hc1
    intro he; apply (bne_iff_ne.mp hc1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Ch ai o) := by
    intro o ho; rw [r21, cpk, add_w_add]; exact hC _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hI', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 0 + (ai + (bi + t))) (by omega) (by rw [r26, Nat.add_assoc ai]) hsrc hC hs
  have hsl' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeA3 hM ha hb hlt
  have g9 : m'.reg (Fin.ofNat 32 9) = w (qv m D g j 2 - qv m D g j 0 + bi + t) :=
    (Rotate.reg_at hm' 9).trans (addWS (vEl (by decide) r9) (vEl (by decide) r24) (by omega))
  have g18 : m'.reg (Fin.ofNat 32 18) = w (ai + 1) := (Rotate.reg_at hm' 18).trans (addLitS (vEl (by decide) r18) (by omega))
  have g23 : m'.reg (Fin.ofNat 32 23) = w (ai + bi + t + 1) :=
    (Rotate.reg_at hm' 23).trans (addLitS (addWS (vEl (by decide) r23) (vEl (by decide) r24) (by omega)) (by omega))
  have hk : RegsAre m' (Qw.regs m g D j (ai + 1) (bi + t) 0 .m3o) := by
    simp only [Qw.regs, RegsAre]
    refine ⟨g9.trans (by rw [Nat.add_assoc]), g18, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 22).trans r22,
      g23.trans (by rw [show ai + bi + t + 1 = ai + 1 + (bi + t) by omega]), (Rotate.reg_at hm' 27).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, _, ⟨hinv, hI', hC', hS1, hS2⟩, hM', by omega, hb⟩, hk⟩
  · unfold bQ prRR iS iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), g23, r23, r24]
    have := iR0 (m := m) (mh := m')
    unfold iR at this; rw [this]
    simp only [w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x23e4` (`m3r`) leaf 2: `C2[bi+t]` copied into the items, `C2` not used up (`m3i`). -/
theorem B9057.leaf_23e4_2 : LeafGoal B9057.plan B9057.plan.cuts[219]! (B9057.plan.leaves addr% B9057 + 0x23e4)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) ai = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : qv m D g j 4 - qv m D g j 2 - bi ≠ t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r25, r24] at hc1
    intro he; apply (bne_iff_ne.mp hc1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 20) + w o) =
      some (Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) o) := by
    intro o ho; rw [r20, cpk, add_w_add]; exact hC _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hI', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 0 + (ai + (bi + t))) (by omega) (by rw [r26, Nat.add_assoc ai]) hsrc hC hs
  have hsl' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeB3 hM ha hb hlt
  have g20 : m'.reg (Fin.ofNat 32 20) = cpk m (qv m D g j 2 - qv m D g j 0 + (bi + (t + 1))) :=
    (Rotate.reg_at hm' 20).trans ((el_next0 r20).trans (congrArg (cpk m) (by omega)))
  have g24 : m'.reg (Fin.ofNat 32 24) = w (t + 1) := (Rotate.reg_at hm' 24).trans (addLitS (vEl (by decide) r24) (by omega))
  have g26 : m'.reg (Fin.ofNat 32 26) = ip m (qv m D g j 0 + (ai + bi + (t + 1))) :=
    (Rotate.reg_at hm' 26).trans ((el_nextI r26).trans (congrArg (ip m) (by omega)))
  have hk : RegsAre m' (Qw.regs m g D j ai bi (t + 1) .m3i) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19, g20,
      (Rotate.reg_at hm' 21).trans ((el_ptr0 (i := 1) rfl).trans r21), (Rotate.reg_at hm' 22).trans r22,
      (Rotate.reg_at hm' 23).trans r23, g24,
      (Rotate.reg_at hm' 25).trans r25, g26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, _, ⟨hinv, hI', hC', hS1, hS2⟩, hM', ha, by omega⟩, hk⟩
  · unfold bQ prRR iS iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      (Rotate.reg_at hm' 23).trans r23, g24, r23, r24]
    simp only [w, BitVec.toNat_ofNat]
    omega

/-- `B9057+0x23e4` (`m3r`) leaf 1: `C1[ai]` copied, `C1` used up → `memcpy(items[..], rest of C2)` (`qdm`). -/
theorem B9057.leaf_23e4_1 : LeafGoal B9057.plan B9057.plan.cuts[219]! (B9057.plan.leaves addr% B9057 + 0x23e4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) ai = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : ai + 1 = qv m D g j 2 - qv m D g j 0 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r18, r19] at hc1
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Ch ai o) := by
    intro o ho; rw [r21, cpk, add_w_add]; exact hC _ (by omega) o (by simp only [cfgE]; omega)
  have hdst : mh.reg (Fin.ofNat 32 26) = ip m (qv m D g j 0 + (ai + (bi + t))) := by rw [r26, Nat.add_assoc ai]
  obtain ⟨hcom', hI', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 0 + (ai + (bi + t))) (by omega) hdst hsrc hC hs
  have hsl' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeA3 hM ha hb hlt
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .qdm) :=
    ⟨(Rotate.reg_at hm' 18).trans (elSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])), trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x24b0 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + (bi + t)) + 1) := (Rotate.reg_at hm' 10).trans (el_nextI hdst)
  have g11 : m'.reg 11 = cpk m (qv m D g j 2 - qv m D g j 0 + (bi + t)) :=
    (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 0) rfl).trans r20)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 4 - qv m D g j 2 - bi - t)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vEl (by decide) r25) (vEl (by decide) r24) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hI' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyCI9 hpre hcom' hpost hI' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x24b0 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨_, done3A (ai := ai + 1) (bi := bi + t) hlv hq hj hinv hS1 hS2 hM' (by omega) (by omega) (by omega) (by omega),
        hI''⟩, hk''⟩
  · unfold bQ prRR prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-- `B9057+0x23e4` (`m3r`) leaf 3: `C2[bi+t]` copied, `C2` used up → `memcpy(items[..], rest of C1)` (`qdm`). -/
theorem B9057.leaf_23e4_3 : LeafGoal B9057.plan B9057.plan.cuts[219]! (B9057.plan.leaves addr% B9057 + 0x23e4)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, Gm, ⟨hinv, hs, hC, hS1, hS2⟩, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) ai = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hend : qv m D g j 4 - qv m D g j 2 - bi = t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r25, r24] at hc1
    have := congrArg BitVec.toNat (beq_iff_eq.mp hc1)
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 20) + w o) =
      some (Ch (qv m D g j 2 - qv m D g j 0 + (bi + t)) o) := by
    intro o ho; rw [r20, cpk, add_w_add]; exact hC _ (by omega) o (by simp only [cfgE]; omega)
  have hdst : mh.reg (Fin.ofNat 32 26) = ip m (qv m D g j 0 + (ai + (bi + t))) := by rw [r26, Nat.add_assoc ai]
  obtain ⟨hcom', hI', hC', hfk⟩ := elToItems hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 0 + (ai + (bi + t))) (by omega) hdst hsrc hC hs
  have hsl' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have hM' := takeB3 hM ha hb hlt
  have hk : RegsAre m' (Qw.regs m g D j 0 0 0 .qdm) :=
    ⟨(Rotate.reg_at hm' 18).trans (elSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])), trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x24b0 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (qv m D g j 0 + (ai + (bi + t)) + 1) := (Rotate.reg_at hm' 10).trans (el_nextI hdst)
  have g11 : m'.reg 11 = cpk m ai := (Rotate.reg_at hm' 11).trans ((el_ptr0 (i := 1) rfl).trans r21)
  have g12 : m'.reg 12 = w (24 * (qv m D g j 2 - qv m D g j 0 - ai)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vEl (by decide) r19) (vEl (by decide) r18) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hI' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk2, hrk⟩ := cpyCI9 hpre hcom' hpost hI' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x24b0 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk2 (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨_, done3B (ai := ai) (bi := bi + t + 1) hlv hq hj hinv hS1 hS2 hM' (by omega) (by omega) rfl (by omega),
        hI''⟩, hk''⟩
  · unfold bQ prRR prZ iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    simp only [Callee.memcpy]
    omega

/-! ## The 2-way branch -/

/-- `B9057+0x3314` (`r2`) leaf 1: `lt(B.first, A.last)` → `memcpy(cache, A)` (`cp`). -/
theorem B9057.leaf_3314_1 : LeafGoal B9057.plan B9057.plan.cuts[230]! (B9057.plan.leaves addr% B9057 + 0x3314)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨⟨Gc, hinv, hs, hlt1, h10⟩, hj⟩, hr⟩ :=
    pwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r19, r21, r23, r27, -⟩ := hr
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  obtain ⟨Ch, hC'⟩ := cacheAny9 hpre hcom'
  have eba := subS (vF (m := m) (by decide) r21) (vF (by decide) r23) (by omega) (by omega)
  have hk : RegsAre m' (Pw.regs m g D j 0 0 0 .cp) := by
    simp only [Pw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans eba, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x3350 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = cpk m 0 := (Rotate.reg_at hm' 10).trans cpkS
  have g11 : m'.reg 11 = ip m (pa m D g j) := (Rotate.reg_at hm' 11).trans (vF (by decide) r19)
  have g12 : m'.reg 12 = w (24 * (pb m D g j - pa m D g j)) := (Rotate.reg_at hm' 12).trans (w24s eba (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' true g10 g11 g12 (by simp only [↓reduceIte]; omega)
      (by simp only [↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyIC9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x3350 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_lo hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, h512, hsl'', ⟨⟨Gc, hinv, hI'', fun e he o ho => ?_⟩, hj⟩,
      hk''⟩
    have := hC'' e (by omega) o ho
    unfold cpyG at this; rw [if_pos ⟨by omega, by omega⟩, Nat.sub_zero] at this; exact this
  · have q23 : m''.reg (Fin.ofNat 32 23) = w (pa m D g j) := C10553.regsAre_get hk'' (by simp [Pw.regs])
    unfold bIn bPw iR
    dsimp only
    rw [hS, hpe, show iS 384 m m'' = pe m D g j by
        unfold iS
        rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
        simp only [w, BitVec.toNat_ofNat]; omega,
      show slS m m'' = lS m D g from pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl'')
        hlv hl28, q23, r23]
    simp only [Callee.memcpy, w, BitVec.toNat_ofNat]
    omega

/-- The cache as 512 elements: a slice of its first `n`, the present bytes after. -/
theorem cacheExt9 {m mh : Machine} (h : Pre cfg m) (hc : Common cfg m mh) {n : Nat} {G : Nat → Nat → Byte}
    (hS : SliceIs cfg.E n (cbase m) mh G) :
    CacheIs m mh (fun i o => if i < n then G i o else (mh.mem (cbase m + w (cfg.E * i + o))).getD 0) := by
  intro e he o ho
  by_cases hi : e < n
  · simp only [hi, if_true]; exact hS e hi o ho
  · simp only [hi, if_false]
    have hp : (mh.mem (cbase m + w (cfg.E * e + o))).isSome := by
      rw [cbase, add_w_add]; exact el_frame h hc (by simp only [cfg_fs, cfgE] at *; omega)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
    simp only [hb, Option.getD_some]

/-- `B9057+0x2c68` (`fin`): one run used up → `memcpy(items[a+ai+bi..], rest of the cache)` (`cpd`). -/
theorem B9057.leaf_2c68_0 : LeafGoal B9057.plan B9057.plan.cuts[222]! (B9057.plan.leaves addr% B9057 + 0x2c68)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, h512, hsl, ⟨hms, hj, hfin⟩, hr⟩ := pwF_iff.mp hA
  obtain ⟨Gc, Gm, hinv, hs, hcache, hout, hI, hle1, hle2⟩ := hms
  have hl28 := lvLen hpre
  obtain ⟨p1, p2, p3, p4⟩ := pw_bounds hlv h512 hj
  have hj2 := (C10553.pair_bounds hlv hj).2.2.2
  have hR : len m % D < D := Nat.mod_lt _ hlv.1
  simp only [Pw.regs, RegsAre] at hr
  obtain ⟨r23, r25, r27, -⟩ := hr
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Pw.slots, pwS1, pwS0, lvBase])
  have hpe : iS 384 m mh = pe m D g j := by
    unfold iS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
    simp only [w, BitVec.toNat_ofNat]; omega
  have hS := pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl) hlv hl28
  refine ⟨by simp, by dsimp only; unfold bIn bPw; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gm := hs.keep fun _ _ _ _ => hall _
  obtain ⟨Ch, hCh, hC'⟩ : ∃ Ch : Nat → Nat → Byte,
      (∀ i o, i < pb m D g j - pa m D g j → Ch i o = Gc (pa m D g j + i) o) ∧ CacheIs m m' Ch :=
    ⟨_, fun i o hi => if_pos hi, cacheExt9 hpre hcom' (hcache.keep fun _ _ _ _ => hall _)⟩
  have hk : RegsAre m' (Pw.regs m g D j 0 0 0 .cpd) := ⟨(Rotate.reg_at hm' 27).trans s248, trivial⟩
  have g1 : m'.reg 1 = w addr% B9057 + 0x2cb8 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ip m (pa m D g j + ai + bi) :=
    (Rotate.reg_at hm' 10).trans (w24v s248 r23 (by decide) (by omega))
  have g11 : m'.reg 11 = cpk m (0 + ai) := (Rotate.reg_at hm' 11).trans (addCpk cpkS (w24s (vF (by decide) r27) (by omega)))
  rw [Nat.zero_add] at g11
  have g12 : m'.reg 12 = w (24 * (pb m D g j - pa m D g j - ai)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vF (by decide) r25) (vF (by decide) r27) (by omega) (by omega)) (by omega))
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x2cb8 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [Pw.slots, pwS1, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsEq hrk hk
  · exact hpc''
  · refine pwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, hpc'', hcom'', hlv, h512, hsl'', ⟨⟨_, ?_, hI''⟩, hj⟩, hk''⟩
    obtain ⟨X, hX⟩ : ∃ X, pa m D g j + ai + bi = X := ⟨_, rfl⟩
    obtain ⟨n, hnn⟩ : ∃ n, pb m D g j - pa m D g j - ai = n := ⟨_, rfl⟩
    rw [hX, hnn]
    refine pinv_step hR hinv hj2 (fun x o hx => ?_) ?_
    · have hx' : x < pa m D g j ∨ pe m D g j ≤ x := hx
      unfold cpyG; rw [if_neg (by omega)]; exact hout x o (by omega)
    · rw [lvRows_two Gc hR]
      have e2 : ∀ G : Nat → Nat → Byte, lvRows cfg.E G (len m / D) (len m % D) D (2 * g) j =
          rowsAt cfg.E G (pa m D g j) (pe m D g j - pa m D g j) := fun G => by
        simp only [lvRows, lv_two, C10553.pa, C10553.pe, show 2 * (j + 1) = 2 * j + 2 by omega]
      have eA : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j) =
          rowsAt cfg.E Gc (pa m D g j) (pb m D g j - pa m D g j) := rfl
      have eB : lvRows cfg.E Gc (len m / D) (len m % D) D g (2 * j + 1) =
          rowsAt cfg.E Gc (pb m D g j) (pe m D g j - pb m D g j) := by
        simp only [lvRows, C10553.pb, C10553.pe, show 2 * j + 1 + 1 = 2 * j + 2 by omega]
      rw [e2, show pe m D g j - pa m D g j = (ai + bi) + n + (pe m D g j - pb m D g j - bi) by omega,
        rowsAt_add, rowsAt_add]
      have q1 : rowsAt cfg.E (cpyG Gm Ch X ai n) (pa m D g j) (ai + bi) = rowsAt cfg.E Gm (pa m D g j) (ai + bi) :=
        C10553.rowsAt_cpyG_out _ _ (.inl (by omega))
      have q2 : rowsAt cfg.E (cpyG Gm Ch X ai n) (pa m D g j + (ai + bi)) n =
          rowsAt cfg.E Gc (pa m D g j + ai) n := by
        simp only [rowsAt]
        refine List.map_congr_left fun t ht => ?_
        simp only [List.mem_range] at ht
        unfold row
        refine List.map_congr_left fun o _ => ?_
        unfold cpyG
        rw [if_pos (by omega), hCh _ _ (by omega)]
        congr 1; omega
      have q3 : rowsAt cfg.E (cpyG Gm Ch X ai n) (pa m D g j + (ai + bi + n)) (pe m D g j - pb m D g j - bi) =
          rowsAt cfg.E Gc (pb m D g j + bi) (pe m D g j - pb m D g j - bi) := by
        rw [show pa m D g j + (ai + bi + n) = pb m D g j + bi by omega]
        exact rowsAt_congr fun t ht o => by
          unfold cpyG; rw [if_neg (by omega)]; exact hout _ o (.inr (by omega))
      rw [q1, q2, q3]
      rw [eA, eB, C10553.drop_rowsAt, C10553.drop_rowsAt, hnn] at hI
      rw [eA, eB]
      have hAB : rowsAt cfg.E Gc (pa m D g j + ai) n = [] ∨
          rowsAt cfg.E Gc (pb m D g j + bi) (pe m D g j - pb m D g j - bi) = [] := by
        rcases hfin with h | h
        · left; rw [show n = 0 by omega]; rfl
        · right; rw [show pe m D g j - pb m D g j - bi = 0 by omega]; rfl
      obtain ⟨hp, hsrt⟩ := MergeInPlace.inv_done hI hAB
      exact ⟨hp, hsrt⟩
  · unfold bIn bPw
    dsimp only
    rw [hS, hpe, show iS 384 m m'' = pe m D g j by
        unfold iS
        rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 384) (v := w (pe m D g j)) (by simp [Pw.slots, pwS1]))]
        simp only [w, BitVec.toNat_ofNat]; omega,
      show slS m m'' = lS m D g from pwSlS (L := [(368, _), (376, _), (384, _)]) (by simpa [Pw.slots, pwS1] using hsl'')
        hlv hl28]
    simp only [Callee.memcpy]
    omega

end ZesuExec.Fn.SortBlock.C9057
