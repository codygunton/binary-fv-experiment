import ZesuExec.Fn.SortBlock.C9057.QwElem

/-!
# `sort.block.block__anon_9057`: the 4-way branch's phase comparisons (programme plan S28)

The comparator calls from the stage phases (`s1r`, `s1k`, `s1m`, `r2`, `r3`, `r5`, `s2`, `s2k`,
`s2m`, `r7`) into the next phase's `lt` answer (`callE_pre`, `callE_post`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR qv qn qf qs7 qfl QwOk cpyG)

set_option maxRecDepth 8000

/-- `items.ptr - 24 + 24·n` is `&items[n - 1]`. -/
theorem q7_pmk {m : Machine} {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 58) : pmk m 24 + w (24 * n) = ip m (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : w (2 ^ 64 - 24) + w (24 * (k + 1)) = w (24 * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]
    omega
  rw [pmk, ip, BitVec.add_assoc, e, Nat.add_sub_cancel]

theorem q7_p368 {m mh : Machine} : (Sym.ptr 0 368).eval (envF cfg m mh) = frame cfg m + w 368 := by
  rw [Sym.eval_ptr]; simp [envF, entryEnv, Env.base]

/-- `s0 - 0x31c0 + 24·n` is `&cache[n - 1]`. -/
theorem q7_c368 {m : Machine} {n : Nat} (h1 : 1 ≤ n) : frame cfg m + w 368 + w (24 * n) = cpk m (n - 1) := by
  rw [cpk, cbase, add_w_add, add_w_add, show 368 + 24 * n = 392 + 24 * (n - 1) by omega]

theorem q7_cpk0 {m : Machine} : cbase m = cpk m 0 := (BitVec.add_zero _).symm

/-- A run from `SF` that writes only below frame offset 392 keeps the frame's bytes from 392 on
(the cache). -/
theorem q7_hiKeep {m mh m' : Machine} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envF cfg m mh) lS m') (hr : 0 < lS.regions.length)
    (hw : (lS.mem.all fun wr => decide (wr.off + wr.n ≤ 392)) = true) :
    ∀ j, 392 ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj1 hj
  rw [show frame cfg m = (envF cfg m mh).base 0 by simp [envF, entryEnv, Env.base],
    hm.mem 0 j hr (by simpa [envF, entryEnv, Env.size] using hj)]
  have hn : memByte (envF cfg m mh) lS.mem 0 j = (envF cfg m mh).byte0 0 j := by
    unfold memByte
    rw [List.find?_eq_none.mpr]
    intro wr hwr
    simp only [List.all_eq_true, decide_eq_true_eq] at hw
    have := hw wr hwr
    simp only [Write.covers, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro _; omega
  rw [hn]
  simp only [Env.byte0, envF, entryEnv, Env.base, List.getD_cons_zero]
  have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by have := cfg.fs_le; omega)
  rw [← frame_eq_low h hj] at this
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
  simp [hb']

theorem q7_cacheKeep {m mh m' : Machine} {Ch : Nat → Nat → Byte}
    (hk : ∀ j, 392 ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hC : CacheIs m mh Ch) : CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase, add_w_add]; exact hk _ (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

/-- Some contents of the cache (its bytes are present: `Common`). -/
theorem q7_cacheAny {m mh : Machine} (h : Pre cfg m) (hc : Common cfg m mh) : ∃ Ch, CacheIs m mh Ch := by
  refine ⟨fun e o => (mh.mem (cbase m + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_⟩
  have hp : (mh.mem (cbase m + w (cfg.E * e + o))).isSome := by
    rw [cbase, add_w_add, frame_eq_low h (by simp only [cfg_fs, cfgE] at *; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  simp only [hb, Option.getD_some]

/-- `24·x` plus a base, `x` any word expression. -/
theorem q7_w24 {env : Env} {b x : Sym} {vb : Word} {n : Nat} (hb : b.eval env = vb) (hx : x.eval env = w n)
    (hn : n < 2 ^ 58) :
    (Sym.bin .add b (.bin .sub (.bin .sll x (.lit 5)) (.bin .sll x (.lit 3)))).eval env = vb + w (24 * n) := by
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, hb, hx]; rw [w24 n hn]

theorem q7_ne {x t : Nat} (ht : t + 1 < 2 ^ 64)
    (h : (w x + (C10553.neg t + 18446744073709551615#64) != 0#64) = true) : x ≠ t + 1 := by
  intro he; apply bne_iff_ne.mp h
  rw [C10553.neg_succ (by omega), BitVec.add_comm, C10553.neg_add_w (by omega), he, BitVec.sub_self]

theorem q7_negdec {t : Nat} (ht : t + 1 < 2 ^ 64) : C10553.neg t + 18446744073709551615#64 = C10553.neg (t + 1) :=
  C10553.neg_succ ht

/-- `B1 ≤ A2`, `A1 ≤ B1`, `A2 ≤ B2` at their ends: the quad is already sorted (10553's `quad_keep`). -/
theorem q7_quadKeep {m : Machine} {g D j : Nat} {Gc : Nat → Nat → Byte} (hlv : LvOk m g D) (hq : QwOk m g D)
    (hj : 4 * j * g < D) (hinv : QInv cfg (G0 cfg m) (len m / D) (len m % D) D g j Gc)
    (hb : ltR Gc (qv m D g j 1) (qv m D g j 1 - 1) = false)
    (hc : ltR Gc (qv m D g j 2) (qv m D g j 2 - 1) = false)
    (hd : ltR Gc (qv m D g j 3) (qv m D g j 3 - 1) = false) :
    QInv cfg (G0 cfg m) (len m / D) (len m % D) D g (j + 1) Gc := by
  have hR : len m % D < D := Nat.mod_lt _ hlv.1
  obtain ⟨h01, h12, h23, h34, -, -, -, -, -, hj4⟩ := C10553.quad_bounds hlv hq hj
  refine qinv_keep hR hinv hj4 ?_
  rw [show lvRows cfg.E Gc (len m / D) (len m % D) D (4 * g) j =
      qr m D g j Gc 0 ++ qr m D g j Gc 1 ++ qr m D g j Gc 2 ++ qr m D g j Gc 3 by rw [lvRows_four Gc hR]; rfl]
  have s : ∀ k < 4, MergeInPlace.Sorted cfg.key (qr m D g j Gc k) := fun k hk => qinv_quad hinv hj4 k hk
  have q1 : qr m D g j Gc 1 = rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) := rfl
  have q2 : qr m D g j Gc 2 = rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2) := rfl
  have q3 : qr m D g j Gc 3 = rowsAt cfg.E Gc (qv m D g j 3) (qv m D g j 4 - qv m D g j 3) := rfl
  have q0 : qr m D g j Gc 0 = rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) := rfl
  have join : ∀ (L : List (List Byte)) (x n : Nat), 0 < n →
      MergeInPlace.Sorted cfg.key (L ++ [row cfg.E Gc (x - 1)]) → MergeInPlace.Sorted cfg.key (rowsAt cfg.E Gc x n) →
      ltR Gc x (x - 1) = false →
      MergeInPlace.Sorted cfg.key (L ++ [row cfg.E Gc (x - 1)] ++ rowsAt cfg.E Gc x n) := by
    intro L x n hn hL hK hlt
    rw [C10553.rowsAt_head Gc hn] at hK ⊢
    exact pair_keep hL hK (pair_keep_all hL hK hlt)
  have last : ∀ x y, x < y → rowsAt cfg.E Gc x (y - x) = rowsAt cfg.E Gc x (y - x - 1) ++ [row cfg.E Gc (y - 1)] :=
    fun x y hxy => by rw [C10553.rowsAt_last Gc (by omega), show x + (y - x) - 1 = y - 1 by omega]
  have s0 := s 0 (by omega); have s1 := s 1 (by omega); have s2 := s 2 (by omega); have s3 := s 3 (by omega)
  rw [q0] at s0; rw [q1] at s1; rw [q2] at s2; rw [q3] at s3
  rw [q0, q1, q2, q3]
  have a1 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0 - 1)) (qv m D g j 1)
    (qv m D g j 2 - qv m D g j 1) (by omega)
    (by rw [← last (qv m D g j 0) (qv m D g j 1) (by omega)]; exact s0) s1 hb
  rw [← last (qv m D g j 0) (qv m D g j 1) (by omega)] at a1
  have a2 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) ++
    rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1 - 1)) (qv m D g j 2)
    (qv m D g j 3 - qv m D g j 2) (by omega)
    (by rw [List.append_assoc, ← last (qv m D g j 1) (qv m D g j 2) (by omega)]; exact a1) s2 hc
  rw [List.append_assoc _ _ [_], ← last (qv m D g j 1) (qv m D g j 2) (by omega)] at a2
  have a3 := join (rowsAt cfg.E Gc (qv m D g j 0) (qv m D g j 1 - qv m D g j 0) ++
    rowsAt cfg.E Gc (qv m D g j 1) (qv m D g j 2 - qv m D g j 1) ++
    rowsAt cfg.E Gc (qv m D g j 2) (qv m D g j 3 - qv m D g j 2 - 1)) (qv m D g j 3)
    (qv m D g j 4 - qv m D g j 3) (by omega)
    (by rw [List.append_assoc _ _ [_], ← last (qv m D g j 2) (qv m D g j 3) (by omega)]; exact a2) s3 hd
  rw [List.append_assoc _ _ [_], ← last (qv m D g j 2) (qv m D g j 3) (by omega)] at a3
  exact a3

theorem B9057.leaf_1c98_0 : LeafGoal B9057.plan B9057.plan.cuts[195]! (B9057.plan.leaves addr% B9057 + 0x1c98)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r23, r24, r25, r26, r27, -⟩ := hr'
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (24 * qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x1f74 := Rotate.reg_at hm' 1
  have e20 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := s256
  have e21 : (Sym.bin .add (.var 24) (.init 0 376 8)).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 24 < 32), r24, s376]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) :=
    (Rotate.reg_at hm' 10).trans ((w24v s256 r25 (by decide) (by omega)).trans (q7_pmk (by omega) (by omega)))
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := (Rotate.reg_at hm' 11).trans e21
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r5) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 20).trans e20, (Rotate.reg_at hm' 21).trans e21,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 4 - 1 < len m := by omega
  have e0 : qv m D g j 2 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10, hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, h1s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1ed0_0 : LeafGoal B9057.plan B9057.plan.cuts[203]! (B9057.plan.leaves addr% B9057 + 0x1ed0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r23, r25, r26, r27, -⟩ := hr'
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r5) :=
    SlotsAre.left (L' := [(304, _), (336, _)]) (SlotsAre.same hall hsl)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x1f74 := Rotate.reg_at hm' 1
  have e21 : (Sym.bin .add (.init 0 248 8) (.var 19)).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 19 < 32), r19, s248]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) :=
    (Rotate.reg_at hm' 10).trans ((w24v s256 r25 (by decide) (by omega)).trans (q7_pmk (by omega) (by omega)))
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := (Rotate.reg_at hm' 11).trans e21
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r5) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 20).trans s256, (Rotate.reg_at hm' 21).trans e21,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 24).trans s248, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 4 - 1 < len m := by omega
  have e0 : qv m D g j 2 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10, hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, h1s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1f00_0 : LeafGoal B9057.plan B9057.plan.cuts[204]! (B9057.plan.leaves addr% B9057 + 0x1f00)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r27, -⟩ := hr'
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s304 : (Sym.init 0 304 8).eval (envF cfg m mh) = w (qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (qv m D g j 4) := lvSlot hsl (by simp [Qw.slots])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = qfl m D g j := lvSlot hsl (by simp [Qw.slots])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (24 * qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r5) :=
    SlotsAre.left (L' := [(304, _), (336, _)]) (SlotsAre.left (L' := [(312, _)]) (SlotsAre.same hall hsl))
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x1f74 := Rotate.reg_at hm' 1
  have e21 : (Sym.bin .add (.init 0 248 8) (.init 0 376 8)).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    simp only [Sym.eval_bin, BinOp.eval, s248, s376]
  have e10 : (Sym.bin .add (.init 0 256 8) (.bin .sub (.bin .sll (.init 0 312 8) (.lit 5))
      (.bin .sll (.init 0 312 8) (.lit 3)))).eval (envF cfg m mh) = ip m (qv m D g j 4 - 1) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s256, s312]
    rw [w24 _ (by omega)]; exact q7_pmk (by omega) (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 4 - 1)) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 2) := (Rotate.reg_at hm' 11).trans e21
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r5) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans s304, (Rotate.reg_at hm' 20).trans s256, (Rotate.reg_at hm' 21).trans e21,
      (Rotate.reg_at hm' 23).trans s368, (Rotate.reg_at hm' 24).trans s248, (Rotate.reg_at hm' 25).trans s312,
      (Rotate.reg_at hm' 26).trans s336, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 4 - 1 < len m := by omega
  have e0 : qv m D g j 2 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10, hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, h1s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), q25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1cd4_0 : LeafGoal B9057.plan B9057.plan.cuts[196]! (B9057.plan.leaves addr% B9057 + 0x1cd4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r21, r22, r23, r24, r25, r27, -⟩ := hr'
  have v24 : (Sym.var 24).eval (envF cfg m mh) = ptr m := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r24
  have v19 : (Sym.var 19).eval (envF cfg m mh) = pmk m 24 := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r19
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r3) := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x1e14 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 3) :=
    (Rotate.reg_at hm' 10).trans (w24v v24 r27 (by decide) (by omega))
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 3 - 1)) :=
    (Rotate.reg_at hm' 11).trans ((w24v v19 r27 (by decide) (by omega)).trans (q7_pmk (by omega) (by omega)))
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r3) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 20).trans r20, (Rotate.reg_at hm' 21).trans r21,
      (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25,
      (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 3 < len m := by omega
  have e0 : qv m D g j 3 - 1 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10', hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, ⟨hinv, hs''⟩, hl1, hlt, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1e14_1 : LeafGoal B9057.plan B9057.plan.cuts[200]! (B9057.plan.leaves addr% B9057 + 0x1e14)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, hl2, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r20, r21, r22, r23, r25, r27, -⟩ := hr'
  have s104 : (Sym.init 0 104 8).eval (envF cfg m mh) = w (len m) := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have s376 : (Sym.init 0 376 8).eval (envF cfg m mh) = w (24 * qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r4) := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x1e50 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.init 0 248 8) (.init 0 376 8)).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    simp only [Sym.eval_bin, BinOp.eval, s248, s376]
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 2) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 2 - 1)) := (Rotate.reg_at hm' 11).trans r20
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r4) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 18).trans s104, (Rotate.reg_at hm' 19).trans s376,
      (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 2 < len m := by omega
  have e0 : qv m D g j 2 - 1 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hcom' hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10', hpc'', hcs⟩ := call_post hpre hcom' hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hcom' hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, ⟨hinv, hs''⟩, hl1, hl2, hlt, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1fec_0 : LeafGoal B9057.plan B9057.plan.cuts[207]! (B9057.plan.leaves addr% B9057 + 0x1fec)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h2s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r21, r23, r25, r26, -⟩ := hr'
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r7) :=
    SlotsAre.left (L' := [(376, _), (384, _)]) (SlotsAre.same hall hsl)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x22f0 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.ptr 0 368) (.bin .sub (.bin .sll (.bin .sub (.var 25) (.var 26)) (.lit 5))
      (.bin .sll (.bin .sub (.var 25) (.var 26)) (.lit 3)))).eval (envF cfg m mh) =
      cpk m (qv m D g j 4 - qv m D g j 0 - 1) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh _ (by decide : 25 < 32),
      envF_vars cfg m mh _ (by decide : 26 < 32), r25, r26, q7_p368]
    rw [wsub (by omega) (by omega), w24 _ (by omega), q7_c368 (by omega)]
  have e9 : (Sym.bin .sub (.var 25) (.var 18)).eval (envF cfg m mh) = w (qv m D g j 4 - qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 25 < 32),
      envF_vars cfg m mh _ (by decide : 18 < 32), r25, r18]
    exact wsub (by omega) (by omega)
  have v21 : (Sym.var 21).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r21
  have g10 : m'.reg 10 = cpk m (qv m D g j 4 - qv m D g j 0 - 1) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = cpk m 0 := (Rotate.reg_at hm' 11).trans (qPtr392.trans q7_cpk0)
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r7) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans e9, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans v21,
      (Rotate.reg_at hm' 23).trans r23, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans s384, trivial⟩
  have e1 : qv m D g j 4 - qv m D g j 0 - 1 < 512 := by omega
  have e0 : 0 < 512 := by omega
  have E1 : EAt m m' (m'.reg 10) Ch _ := .inr ⟨hC', e1, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch _ := .inr ⟨hC', e0, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact cpk_ne hpre e1 e0 (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10, hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'.keep hik⟩, cache_frame hfk hC'⟩, h1s, h2s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_2234_0 : LeafGoal B9057.plan B9057.plan.cuts[213]! (B9057.plan.leaves addr% B9057 + 0x2234)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h2s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r20, r25, r26, -⟩ := hr'
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = qfl m D g j := lvSlot hsl (by simp [Qw.slots])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r7) :=
    SlotsAre.left (L' := [(376, _), (384, _)]) (SlotsAre.same hall hsl)
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x22f0 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.ptr 0 368) (.bin .sub (.bin .sll (.bin .sub (.var 25) (.var 26)) (.lit 5))
      (.bin .sll (.bin .sub (.var 25) (.var 26)) (.lit 3)))).eval (envF cfg m mh) =
      cpk m (qv m D g j 4 - qv m D g j 0 - 1) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envF_vars cfg m mh _ (by decide : 25 < 32),
      envF_vars cfg m mh _ (by decide : 26 < 32), r25, r26, q7_p368]
    rw [wsub (by omega) (by omega), w24 _ (by omega), q7_c368 (by omega)]
  have e9 : (Sym.bin .sub (.var 25) (.var 18)).eval (envF cfg m mh) = w (qv m D g j 4 - qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 25 < 32),
      envF_vars cfg m mh _ (by decide : 18 < 32), r25, r18]
    exact wsub (by omega) (by omega)
  have g10 : m'.reg 10 = cpk m (qv m D g j 4 - qv m D g j 0 - 1) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = cpk m 0 := (Rotate.reg_at hm' 11).trans (qPtr392.trans q7_cpk0)
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r7) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans e9, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans r20,
      (Rotate.reg_at hm' 23).trans s368, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans s384, trivial⟩
  have e1 : qv m D g j 4 - qv m D g j 0 - 1 < 512 := by omega
  have e0 : 0 < 512 := by omega
  have E1 : EAt m m' (m'.reg 10) Ch _ := .inr ⟨hC', e1, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch _ := .inr ⟨hC', e0, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact cpk_ne hpre e1 e0 (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10, hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'.keep hik⟩, cache_frame hfk hC'⟩, h1s, h2s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_227c_0 : LeafGoal B9057.plan B9057.plan.cuts[214]! (B9057.plan.leaves addr% B9057 + 0x227c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h2s⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r19, r20, -⟩ := hr'
  have s304 : (Sym.init 0 304 8).eval (envF cfg m mh) = w (qv m D g j 2) := lvSlot hsl (by simp [Qw.slots])
  have s312 : (Sym.init 0 312 8).eval (envF cfg m mh) = w (qv m D g j 4) := lvSlot hsl (by simp [Qw.slots])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = qfl m D g j := lvSlot hsl (by simp [Qw.slots])
  have s384 : (Sym.init 0 384 8).eval (envF cfg m mh) = ip m (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r7) :=
    SlotsAre.left (L' := [(376, _), (384, _)])
      (SlotsAre.left (L' := [(280, _), (304, _), (312, _), (336, _)]) (SlotsAre.same hall hsl))
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x22f0 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.ptr 0 368) (.bin .sub (.bin .sll (.bin .sub (.init 0 312 8) (.init 0 336 8)) (.lit 5))
      (.bin .sll (.bin .sub (.init 0 312 8) (.init 0 336 8)) (.lit 3)))).eval (envF cfg m mh) =
      cpk m (qv m D g j 4 - qv m D g j 0 - 1) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s312, s336, q7_p368]
    rw [wsub (by omega) (by omega), w24 _ (by omega), q7_c368 (by omega)]
  have e9 : (Sym.bin .sub (.init 0 312 8) (.init 0 304 8)).eval (envF cfg m mh) =
      w (qv m D g j 4 - qv m D g j 2) := by
    simp only [Sym.eval_bin, BinOp.eval, s312, s304]
    exact wsub (by omega) (by omega)
  have g10 : m'.reg 10 = cpk m (qv m D g j 4 - qv m D g j 0 - 1) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = cpk m 0 := (Rotate.reg_at hm' 11).trans (qPtr392.trans q7_cpk0)
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r7) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans e9, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans r20,
      (Rotate.reg_at hm' 23).trans s368, (Rotate.reg_at hm' 25).trans s312, (Rotate.reg_at hm' 27).trans s384, trivial⟩
  have e1 : qv m D g j 4 - qv m D g j 0 - 1 < 512 := by omega
  have e0 : 0 < 512 := by omega
  have E1 : EAt m m' (m'.reg 10) Ch _ := .inr ⟨hC', e1, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch _ := .inr ⟨hC', e0, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact cpk_ne hpre e1 e0 (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10, hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'.keep hik⟩, cache_frame hfk hC'⟩, h1s, h2s, h10⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), q25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_22f0_1 : LeafGoal B9057.plan B9057.plan.cuts[215]! (B9057.plan.leaves addr% B9057 + 0x22f0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h2s, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r23, r25, r27, -⟩ := hr'
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r8) := SlotsAre.same hall hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := hC.keep fun _ _ _ _ => hall _
  have g1 : m'.reg 1 = w addr% B9057 + 0x2324 := Rotate.reg_at hm' 1
  have v19 : (Sym.var 19).eval (envF cfg m mh) = w (qv m D g j 2 - qv m D g j 0) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r19
  have e10 : (Sym.bin .add (.ptr 0 392) (.bin .sub (.bin .sll (.var 19) (.lit 5))
      (.bin .sll (.var 19) (.lit 3)))).eval (envF cfg m mh) = cpk m (qv m D g j 2 - qv m D g j 0) :=
    w24v (m := m) qPtr392 r19 (by decide) (by omega)
  have e11 : (Sym.bin .add (.ptr 0 368) (.bin .sub (.bin .sll (.var 19) (.lit 5))
      (.bin .sll (.var 19) (.lit 3)))).eval (envF cfg m mh) = cpk m (qv m D g j 2 - qv m D g j 0 - 1) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, v19, q7_p368]
    rw [w24 _ (by omega), q7_c368 (by omega)]
  have e22 : (Sym.bin .sub (.bin .sll (.var 19) (.lit 5)) (.bin .sll (.var 19) (.lit 3))).eval (envF cfg m mh) =
      w (24 * (qv m D g j 2 - qv m D g j 0)) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, v19]
    rw [w24 _ (by omega)]
  have g10 : m'.reg 10 = cpk m (qv m D g j 2 - qv m D g j 0) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = cpk m (qv m D g j 2 - qv m D g j 0 - 1) := (Rotate.reg_at hm' 11).trans e11
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r8) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans r9, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans r20,
      (Rotate.reg_at hm' 21).trans e10, (Rotate.reg_at hm' 22).trans e22, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 2 - qv m D g j 0 < 512 := by omega
  have e0 : qv m D g j 2 - qv m D g j 0 - 1 < 512 := by omega
  have E1 : EAt m m' (m'.reg 10) Ch _ := .inr ⟨hC', e1, g10⟩
  have E0 : EAt m m' (m'.reg 11) Ch _ := .inr ⟨hC', e0, g11⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callE_pre hpre hcom' E1 E0 (by rw [g10, g11]; exact cpk_ne hpre e1 e0 (by omega))
      (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', h10', hpc'', hcs, hfk, hik⟩ := callE_post hpre hcom' E1 E0 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs'.keep hik⟩, cache_frame hfk hC'⟩, h1s, h2s, hlt, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1f74_0 : LeafGoal B9057.plan B9057.plan.cuts[205]! (B9057.plan.leaves addr% B9057 + 0x1f74)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have v24 : (Sym.var 24).eval (envF cfg m mh) = ptr m := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r24
  have v20 : (Sym.var 20).eval (envF cfg m mh) = pmk m 24 := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r20
  have v21 : (Sym.var 21).eval (envF cfg m mh) = ip m (qv m D g j 2) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r21
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hK0 := lvSlotsKeep hm' (by decide) (by rfl) (SlotsAre.left (L' := [(376, _), (384, _)]) hsl)
  have hK1 := lvSlotsKeep hm' (by decide) (by rfl) (SlotsAre.right (L' := [(376, _), (384, _)]) hsl).2
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r6) :=
    SlotsAre.append hK0
      ⟨lvU64Val hm' (by decide) (off := 376) (sv := .var 21) rfl (by decide) v21, hK1.1, trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : CacheIs m m' Ch := q7_cacheKeep (q7_hiKeep hpre hcom hm' (by decide) (by decide)) hC
  have g1 : m'.reg 1 = w addr% B9057 + 0x2030 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.var 24) (.bin .sub (.bin .sll (.var 27) (.lit 5))
      (.bin .sll (.var 27) (.lit 3)))).eval (envF cfg m mh) = ip m (qv m D g j 3) :=
    w24v v24 r27 (by decide) (by omega)
  have e19 : (Sym.bin .sub (.var 18) (.var 26)).eval (envF cfg m mh) = w (qv m D g j 2 - qv m D g j 0) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 18 < 32),
      envF_vars cfg m mh _ (by decide : 26 < 32), r18, r26]
    exact wsub (by omega) (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 3) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 3 - 1)) :=
    (Rotate.reg_at hm' 11).trans ((w24v v20 r27 (by decide) (by omega)).trans (q7_pmk (by omega) (by omega)))
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r6) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans e19, (Rotate.reg_at hm' 21).trans e10,
      (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 26).trans r26, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 3 < len m := by omega
  have e0 : qv m D g j 3 - 1 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10', hpc'', hcs⟩ := call_post hpre hst.1 hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hst.1 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, Ch, ⟨⟨hinv, hs''⟩, cache_frame hfk hC'⟩, h1s, hlt, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1c08_0 : LeafGoal B9057.plan B9057.plan.cuts[193]! (B9057.plan.leaves addr% B9057 + 0x1c08)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hK := lvSlotsKeep hm' (by decide) (by rfl) hsl
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r2) :=
    SlotsAre.append (SlotsAre.append (SlotsAre.append (SlotsAre.left (L' := [(376, _)]) hK)
      ⟨lvU64Val hm' (by decide) (off := 360) (sv := .var 21) rfl (by decide) ((v 21 (by decide)).trans r21),
        lvU64Val hm' (by decide) (off := 368) (sv := .var 23) rfl (by decide) ((v 23 (by decide)).trans r23), trivial⟩)
      ⟨(SlotsAre.right hK).1,
        lvU64Val hm' (by decide) (off := 384) (sv := .var 9) rfl (by decide) ((v 9 (by decide)).trans r9), trivial⟩)
      ⟨lvU64Val hm' (by decide) (off := 304) (sv := .var 18) rfl (by decide) ((v 18 (by decide)).trans r18),
        lvU64Val hm' (by decide) (off := 336) (sv := .var 26) rfl (by decide) ((v 26 (by decide)).trans r26), trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have g1 : m'.reg 1 = w addr% B9057 + 0x1cd4 := Rotate.reg_at hm' 1
  have e10 : (Sym.bin .add (.var 24) (.bin .sub (.bin .sll (.var 22) (.lit 5))
      (.bin .sll (.var 22) (.lit 3)))).eval (envF cfg m mh) = ip m (qv m D g j 1) :=
    w24v ((v 24 (by decide)).trans r24) r22 (by decide) (by omega)
  have g10 : m'.reg 10 = ptr m + w (cfg.E * qv m D g j 1) := (Rotate.reg_at hm' 10).trans e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (qv m D g j 1 - 1)) :=
    (Rotate.reg_at hm' 11).trans ((w24v ((v 19 (by decide)).trans r19) r22 (by decide) (by omega)).trans
      (q7_pmk (by omega) (by omega)))
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r2) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans e10, (Rotate.reg_at hm' 19).trans r19, (Rotate.reg_at hm' 20).trans r20,
      (Rotate.reg_at hm' 21).trans r21, (Rotate.reg_at hm' 22).trans r22, (Rotate.reg_at hm' 23).trans r23,
      (Rotate.reg_at hm' 24).trans r24, (Rotate.reg_at hm' 25).trans r25, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  have e1 : qv m D g j 1 < len m := by omega
  have e0 : qv m D g j 1 - 1 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10', hpc'', hcs⟩ := call_post hpre hst.1 hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hst.1 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, ⟨hinv, hs''⟩, hlt, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, -, q25, -⟩ := hk3
    unfold bQ prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound]
    omega

theorem B9057.leaf_1cd4_1 : LeafGoal B9057.plan B9057.plan.cuts[196]! (B9057.plan.leaves addr% B9057 + 0x1cd4)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r21, r22, r23, r24, r25, r27, -⟩ := hr'
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have s296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (2 * lS m D g) := lvSlot hsl (by simp [Qw.slots, qG, qB])
  have s336 : (Sym.init 0 336 8).eval (envF cfg m mh) = w (qv m D g j 0) := lvSlot hsl (by simp [Qw.slots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := lvSlot hsl (by simp [Qw.slots, qG])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := lvSlot hsl (by simp [Qw.slots, qG])
  have q0 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 0).1
  have q1 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 1).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl] at q0 q1
  have e25 : (Sym.bin .add (.bin .add (.bin .add (.init 0 296 8) (.init 0 336 8)) (.init 0 352 8))
      (.init 0 344 8)).eval (envF cfg m mh) = w (qv m D g j 2) := by
    simp only [Sym.eval_bin, BinOp.eval, s296, s336, s352, s344, C10553.w_add]
    congr 1; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .m1o) :=
    SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) (off := 312) (sv := .var 25) rfl (by decide) ((v 25 (by decide)).trans r25), trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  obtain ⟨Ch, hC⟩ := q7_cacheAny hpre hst.1
  have g18 : m'.reg (Fin.ofNat 32 18) = w (0 + 0) := by rw [Rotate.reg_at hm' 18]; rfl
  have s0 : MergeInPlace.Sorted cfg.key (qr m D g j Gc 0) := qinv_quad hinv hj4 0 (by omega)
  have s1 : MergeInPlace.Sorted cfg.key (qr m D g j Gc 1) := qinv_quad hinv hj4 1 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC⟩, ⟨MergeInPlace.inv_init s0 s1, Nat.zero_le _, Nat.zero_le _⟩, by omega, by omega⟩,
      ⟨(Rotate.reg_at hm' 9).trans ((v 22 (by decide)).trans r22), g18, (Rotate.reg_at hm' 22).trans r22,
        (Rotate.reg_at hm' 25).trans e25, (Rotate.reg_at hm' 26).trans s336, (Rotate.reg_at hm' 27).trans r27,
        trivial⟩⟩
  · unfold bQ prZ prRR iR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      g18, r25]
    have := iR0 (m := m) (mh := m'); unfold iR at this; rw [this]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_2030_1 : LeafGoal B9057.plan B9057.plan.cuts[208]! (B9057.plan.leaves addr% B9057 + 0x2030)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, hl1, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r18, r19, r21, r25, r26, r27, -⟩ := hr'
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (4 * lS m D g) := lvSlot hsl (by simp [Qw.slots, qG, qB])
  have s296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (2 * lS m D g) := lvSlot hsl (by simp [Qw.slots, qG, qB])
  have s320 : (Sym.init 0 320 8).eval (envF cfg m mh) = w (qf m D g j 3) := lvSlot hsl (by simp [Qw.slots, qG])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (qf m D g j 2) := lvSlot hsl (by simp [Qw.slots, qG])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := lvSlot hsl (by simp [Qw.slots, qG])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := lvSlot hsl (by simp [Qw.slots, qG])
  have q0 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 0).1
  have q1 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 1).1
  have q2 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 2).1
  have q3 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 3).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl,
    show (3 : Nat) + 1 = 4 from rfl] at q0 q1 q2 q3
  have eE : (Sym.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.init 0 288 8) (.var 26)) (.init 0 352 8))
      (.init 0 344 8)) (.init 0 328 8)) (.init 0 320 8)).eval (envF cfg m mh) = w (qv m D g j 4) := by
    simp only [Sym.eval_bin, BinOp.eval, s288, s320, s328, s344, s352, v 26 (by decide), r26, C10553.w_add]
    congr 1; omega
  have eX : (Sym.bin .add (.bin .add (.init 0 296 8) (.init 0 352 8)) (.init 0 344 8)).eval (envF cfg m mh) =
      w (qv m D g j 2 - qv m D g j 0) := by
    simp only [Sym.eval_bin, BinOp.eval, s296, s344, s352, C10553.w_add]
    congr 1; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .m2o) :=
    SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) (off := 280) rfl (by decide) eE,
        lvU64Val hm' (by decide) (off := 304) (sv := .var 18) rfl (by decide) ((v 18 (by decide)).trans r18),
        lvU64Val hm' (by decide) (off := 312) (sv := .var 25) rfl (by decide) ((v 25 (by decide)).trans r25),
        lvU64Val hm' (by decide) (off := 336) (sv := .var 26) rfl (by decide) ((v 26 (by decide)).trans r26), trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : CacheIs m m' Ch := q7_cacheKeep (q7_hiKeep hpre hcom hm' (by decide) (by decide)) hC
  have g23 : m'.reg (Fin.ofNat 32 23) = w (0 + 0) := by rw [Rotate.reg_at hm' 23]; rfl
  have s2 : MergeInPlace.Sorted cfg.key (qr m D g j Gc 2) := qinv_quad hinv hj4 2 (by omega)
  have s3 : MergeInPlace.Sorted cfg.key (qr m D g j Gc 3) := qinv_quad hinv hj4 3 (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, ⟨⟨hinv, hs'⟩, hC'⟩, h1s, ⟨MergeInPlace.inv_init s2 s3, Nat.zero_le _, Nat.zero_le _⟩,
        by omega, by omega⟩,
      ⟨(Rotate.reg_at hm' 14).trans ((q7_w24 qPtr392 eX (by omega)).trans (by rfl)),
        (Rotate.reg_at hm' 15).trans eE, (Rotate.reg_at hm' 18).trans r18, (Rotate.reg_at hm' 19).trans r19, g23,
        (Rotate.reg_at hm' 26).trans ((v 27 (by decide)).trans r27), (Rotate.reg_at hm' 27).trans r27, trivial⟩⟩
  · unfold bQ prZ prRR iR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      g23, r25]
    have := iR0 (m := m) (mh := m'); unfold iR at this; rw [this]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_2324_1 : LeafGoal B9057.plan B9057.plan.cuts[216]! (B9057.plan.leaves addr% B9057 + 0x2324)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, h2s, hl1, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -, -, -, -, hj4⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r19, r20, r21, r22, r23, r25, r27, -⟩ := hr'
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (4 * lS m D g) := lvSlot hsl (by simp [Qw.slots, qG, qB])
  have s320 : (Sym.init 0 320 8).eval (envF cfg m mh) = w (qf m D g j 3) := lvSlot hsl (by simp [Qw.slots, qG])
  have s328 : (Sym.init 0 328 8).eval (envF cfg m mh) = w (qf m D g j 2) := lvSlot hsl (by simp [Qw.slots, qG])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (qf m D g j 1) := lvSlot hsl (by simp [Qw.slots, qG])
  have s352 : (Sym.init 0 352 8).eval (envF cfg m mh) = w (qf m D g j 0) := lvSlot hsl (by simp [Qw.slots, qG])
  have q0 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 0).1
  have q1 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 1).1
  have q2 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 2).1
  have q3 := (C10553.quad_succ (m := m) (g := g) (j := j) hlv.1 3).1
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl,
    show (3 : Nat) + 1 = 4 from rfl] at q0 q1 q2 q3
  have e22 : (Sym.bin .add (.bin .add (.bin .add (.bin .add (.init 0 288 8) (.init 0 344 8)) (.init 0 328 8))
      (.init 0 320 8)) (.init 0 352 8)).eval (envF cfg m mh) = w (qv m D g j 4 - qv m D g j 0) := by
    simp only [Sym.eval_bin, BinOp.eval, s288, s320, s328, s344, s352, C10553.w_add]
    congr 1; omega
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .m3o) :=
    SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) (off := 312) (sv := .var 25) rfl (by decide) ((v 25 (by decide)).trans r25), trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have hC' : CacheIs m m' Ch := q7_cacheKeep (q7_hiKeep hpre hcom hm' (by decide) (by decide)) hC
  have g18 : m'.reg (Fin.ofNat 32 18) = w 0 := by rw [Rotate.reg_at hm' 18]; rfl
  have g23 : m'.reg (Fin.ofNat 32 23) = w (0 + 0) := by rw [Rotate.reg_at hm' 23]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, 0, 0, 0, hpre, he, hst.1, hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, Ch, Gc, ⟨hinv, hs', hC', h1s, h2s⟩,
        ⟨fun _ _ _ => rfl, MergeInPlace.inv_init h1s.2 h2s.2, Nat.zero_le _, Nat.zero_le _⟩, by omega, by omega⟩,
      ⟨(Rotate.reg_at hm' 9).trans ((v 19 (by decide)).trans r19), g18, (Rotate.reg_at hm' 19).trans r19,
        (Rotate.reg_at hm' 22).trans e22, g23, (Rotate.reg_at hm' 27).trans r27, trivial⟩⟩
  · unfold bQ prZ prRR iR iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      g23, r25]
    have := iR0 (m := m) (mh := m'); unfold iR at this; rw [this]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_2148_0 : LeafGoal B9057.plan B9057.plan.cuts[211]! (B9057.plan.leaves addr% B9057 + 0x2148)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 3 + bi + t) (qv m D g j 2 + ai) = false :=
    res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : qv m D g j 2 + ai + 1 ≠ qv m D g j 3 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r18, r27] at hc1
    intro he; apply (bne_iff_ne.mp hc1)
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have s280 : (Sym.init 3 280 8).eval (envEl 21 22 20 m mh) = w (qv m D g j 4) :=
    C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [Qw.slots]))
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 22) + w o) = some (Gc (qv m D g j 2 + ai) o) := by
    intro o ho; rw [r22, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inr ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (by omega) r20 hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have g18 : m'.reg (Fin.ofNat 32 18) = w (qv m D g j 2 + (ai + 1)) := by
    rw [Rotate.reg_at hm' 18]
    show (Sym.bin .add (.var 18) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r18]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, w, BitVec.toNat_ofNat]; omega
  have g23 : m'.reg (Fin.ofNat 32 23) = w (ai + 1 + (bi + t)) := by
    rw [Rotate.reg_at hm' 23]
    show (Sym.bin .add (.bin .sub (.var 23) (.var 9)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r23, r9]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, C10553.neg, w, BitVec.toNat_ofNat]; omega
  have g26 : m'.reg (Fin.ofNat 32 26) = w (qv m D g j 3 + (bi + t)) := by
    rw [Rotate.reg_at hm' 26]
    show (Sym.bin .sub (.var 26) (.var 9)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envEl, entryEnv]
    rw [r26, r9]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, C10553.neg, w, BitVec.toNat_ofNat]; omega
  have g14 : m'.reg (Fin.ofNat 32 14) = _ := (Rotate.reg_at hm' 14).trans r25
  have g15 : m'.reg (Fin.ofNat 32 15) = _ := (Rotate.reg_at hm' 15).trans s280
  have g19 : m'.reg (Fin.ofNat 32 19) = _ := (Rotate.reg_at hm' 19).trans r19
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  have h1s' : St1 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (qv m D g j 2 + ai) 1) := by
    show MergeInPlace.MergeOf _ _ _ (rowsAt _ _ 0 _)
    rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1s
  have hM' : M2 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (qv m D g j 2 + ai) 1)
      (ai + 1) (bi + t) := by
    obtain ⟨hI, -, -⟩ := hM
    have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 2) (n := qv m D g j 3 - qv m D g j 2)
      (k := ai) (by omega)
    have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 3) (n := qv m D g j 4 - qv m D g j 3)
      (k := bi + t) (by omega)
    have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi + t)
      (qv m D g j 2 + ai)
    refine ⟨?_, by omega, by omega⟩
    show MergeInPlace.Inv _ _ _ (rowsAt cfg.E _ (qv m D g j 2 - qv m D g j 0) (ai + 1 + (bi + t))) _ _
    rw [show ai + 1 + (bi + t) = ai + bi + t + 1 by omega, hR]
    have hI' : MergeInPlace.Inv cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3)
        (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (ai + bi + t))
        (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1))
        (row cfg.E Gc (qv m D g j 3 + (bi + t)) :: (qr m D g j Gc 3).drop (bi + t + 1)) := by
      rw [← dA, ← dB, show ai + bi + t = ai + (bi + t) by omega]; exact hI
    have := C10553.inv_takeA hI' (by rw [← Nat.add_assoc]; exact hlt)
    rw [show (row cfg.E Gc (qv m D g j 3 + (bi + t)) :: (qr m D g j Gc 3).drop (bi + t + 1)) =
      (qr m D g j Gc 3).drop (bi + t) from dB.symm] at this
    exact this
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai + 1, bi + t, 0, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, _, ⟨⟨hinv, hs'⟩, hC'⟩, h1s', hM', by omega, by omega⟩,
      ⟨g14, g15, g18, g19, g23, g26, g27, trivial⟩⟩
  · unfold bQ prRR prRN iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])), iR0]
    unfold iR
    rw [g23, r23, r9, C10553.neg_toNat (by omega)]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_2148_2 : LeafGoal B9057.plan B9057.plan.cuts[211]! (B9057.plan.leaves addr% B9057 + 0x2148)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, Ch, ⟨⟨hinv, hs⟩, hC⟩, h1s, hM, ha, hb, h10⟩,
    hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  have h128 := hq.1
  obtain ⟨hab, hbc, hcd, hde, hel, f1, f2, f3, f4, -⟩ := C10553.quad_bounds hlv hq hj
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  have hlt : ltR Gc (qv m D g j 3 + bi + t) (qv m D g j 2 + ai) = true :=
    res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envEl, entryEnv] using hc _ List.mem_cons_self)
  have hne : qv m D g j 4 - (qv m D g j 3 + bi) ≠ t + 1 := by
    have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv] at hc1
    rw [r24, r9] at hc1
    exact q7_ne (by omega) hc1
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 21) + w o) = some (Gc (qv m D g j 3 + bi + t) o) := by
    intro o ho; rw [r21, ip, add_w_add]; exact hs _ (by omega) o (by simp only [cfgE]; omega)
  obtain ⟨hcom', hC', hs', hfk⟩ := elToCache hpre hcom hm' hso rfl rfl (.inl ⟨rfl, rfl⟩) rfl rfl
    (k := qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (by omega) r20 hsrc hC hs
  have hsl' := slots_lo hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl
  have g9 : m'.reg (Fin.ofNat 32 9) = C10553.neg (t + 1) := by
    rw [Rotate.reg_at hm' 9]
    show (Sym.bin .add (.var 9) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envEl, entryEnv]
    rw [r9]; exact q7_negdec (by omega)
  have g20 : m'.reg (Fin.ofNat 32 20) = cpk m (qv m D g j 2 - qv m D g j 0 + (ai + bi + (t + 1))) := by
    rw [Rotate.reg_at hm' 20]
    show (Sym.ptr 2 24).eval _ = _
    rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [r20, show BitVec.ofInt 64 24 = w 24 from rfl,
      show qv m D g j 2 - qv m D g j 0 + (ai + bi + (t + 1)) = qv m D g j 2 - qv m D g j 0 + (ai + bi + t) + 1 by omega,
      ← cpk_add (n := 1)]
  have g21 : m'.reg (Fin.ofNat 32 21) = ip m (qv m D g j 3 + bi + (t + 1)) := by
    rw [Rotate.reg_at hm' 21]
    show (Sym.ptr 0 24).eval _ = _
    rw [Sym.eval_ptr]; simp only [envEl, entryEnv, Env.base, List.getD_cons_zero]
    rw [r21, show BitVec.ofInt 64 24 = w 24 from rfl,
      show qv m D g j 3 + bi + (t + 1) = qv m D g j 3 + bi + t + 1 by omega, ← ip_add (n := 1)]
  have g18 : m'.reg (Fin.ofNat 32 18) = _ := (Rotate.reg_at hm' 18).trans r18
  have g19 : m'.reg (Fin.ofNat 32 19) = _ := (Rotate.reg_at hm' 19).trans r19
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (qv m D g j 2 + ai) :=
    (Rotate.reg_at hm' 22).trans ((el_ptr0 (i := 1) rfl).trans r22)
  have g23 : m'.reg (Fin.ofNat 32 23) = _ := (Rotate.reg_at hm' 23).trans r23
  have g24 : m'.reg (Fin.ofNat 32 24) = _ := (Rotate.reg_at hm' 24).trans r24
  have g25 : m'.reg (Fin.ofNat 32 25) = _ := (Rotate.reg_at hm' 25).trans r25
  have g26 : m'.reg (Fin.ofNat 32 26) = _ := (Rotate.reg_at hm' 26).trans r26
  have g27 : m'.reg (Fin.ofNat 32 27) = _ := (Rotate.reg_at hm' 27).trans r27
  have h1s' : St1 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (qv m D g j 3 + bi + t) 1) := by
    show MergeInPlace.MergeOf _ _ _ (rowsAt _ _ 0 _)
    rw [C10553.rowsAt_cpyG_out _ _ (.inl (by omega))]; exact h1s
  have hM' : M2 m D g j Gc (cpyG Ch Gc (qv m D g j 2 - qv m D g j 0 + (ai + bi + t)) (qv m D g j 3 + bi + t) 1)
      ai (bi + (t + 1)) := by
    obtain ⟨hI, -, -⟩ := hM
    have dA := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 2) (n := qv m D g j 3 - qv m D g j 2)
      (k := ai) (by omega)
    have dB := C10553.drop_rowsAt_cons (E := cfg.E) Gc (a := qv m D g j 3) (n := qv m D g j 4 - qv m D g j 3)
      (k := bi + t) (by omega)
    have hR := C10553.rowsAt_cpy_snoc (E := cfg.E) Ch Gc (qv m D g j 2 - qv m D g j 0) (ai + bi + t)
      (qv m D g j 3 + bi + t)
    refine ⟨?_, by omega, by omega⟩
    show MergeInPlace.Inv _ _ _ (rowsAt cfg.E _ (qv m D g j 2 - qv m D g j 0) (ai + (bi + (t + 1)))) _ _
    rw [show ai + (bi + (t + 1)) = ai + bi + t + 1 by omega, hR, show bi + (t + 1) = bi + t + 1 by omega]
    have hI' : MergeInPlace.Inv cfg.key (qr m D g j Gc 2) (qr m D g j Gc 3)
        (rowsAt cfg.E Ch (qv m D g j 2 - qv m D g j 0) (ai + bi + t))
        (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1))
        (row cfg.E Gc (qv m D g j 3 + (bi + t)) :: (qr m D g j Gc 3).drop (bi + t + 1)) := by
      rw [← dA, ← dB, show ai + bi + t = ai + (bi + t) by omega]; exact hI
    have := C10553.inv_takeB hI' (by rw [← Nat.add_assoc]; exact hlt)
    rw [show (row cfg.E Gc (qv m D g j 2 + ai) :: (qr m D g j Gc 2).drop (ai + 1)) =
      (qr m D g j Gc 2).drop ai from dA.symm, ← Nat.add_assoc] at this
    exact this
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t + 1, hpre, he, hcom', hlv, ⟨hq, hj⟩, hsl',
      ⟨Gc, _, ⟨⟨hinv, hs'⟩, hC'⟩, h1s', hM', ha, by omega⟩,
      ⟨g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, trivial⟩⟩
  · unfold bQ prRN iS slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 312) (v := w (qv m D g j 4)) (by simp [Qw.slots]))]
    unfold iR
    rw [g23, g9, r23, r9, C10553.neg_toNat (by omega), C10553.neg_toNat (by omega)]
    simp only [w, BitVec.toNat_ofNat]
    omega

theorem B9057.leaf_1e50_0 : LeafGoal B9057.plan B9057.plan.cuts[201]! (B9057.plan.leaves addr% B9057 + 0x1e50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, hl2, hl3, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have hlt4 := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hinv' := q7_quadKeep hlv hq hj hinv hl2 hlt4 hl3
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r25, r27, -⟩ := hr'
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have s112 : (Sym.init 0 112 8).eval (envF cfg m mh) = w (lS m D g) := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0])
  have s120 : (Sym.init 0 120 8).eval (envF cfg m mh) = w D := lvSlot hsl (by simp [Qw.slots, qG, qB, pwS0, lvBase])
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, v 25 (by decide), v 18 (by decide), r25, r18] at hc1
  have hlt : qv m D g j 4 < len m := by
    rw [C10553.w_ult (by omega) (by omega)] at hc1; simpa using hc1
  have e10 : (Sym.bin .sub (.var 21) (.bin .and (.bin .add (.var 23) (.lit 18446744073709551615))
      (.init 0 120 8))).eval (envF cfg m mh) = w (qn m D g (j + 1) 0) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, v 21 (by decide), v 23 (by decide), r21, r23, s120]
    exact qwN hlv hl28
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hs2 := lvSpS0 hcom hm' rfl rfl
  have hcom' := common_keep hpre hcom hall hs2.1 hs2.2
  have hsl' := SlotsAre.same hall hsl
  have hqB : SlotsAre m' (frame cfg m) (qB m g D) :=
    SlotsAre.left (L' := [(320, _), (328, _), (344, _), (352, _)]) (SlotsAre.left (L' := [(360, _), (368, _)])
      (SlotsAre.left (L' := [(376, _), (384, _)]) (SlotsAre.left (L' := [(304, _), (336, _)]) hsl')))
  have g25 : m'.reg (Fin.ofNat 32 25) = w (qv m D g j 4) := (Rotate.reg_at hm' 25).trans r25
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwH_tgt hpre he hcom' hlv hq hlt hqB hinv' (hs.keep fun _ _ _ _ => hall _)
      ((Rotate.reg_at hm' 10).trans e10) ((Rotate.reg_at hm' 22).trans s120)
      ((Rotate.reg_at hm' 24).trans s112) g25
  · unfold bQ bQh prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      g25, r25]
    omega

theorem B9057.leaf_1e50_1 : LeafGoal B9057.plan B9057.plan.cuts[201]! (B9057.plan.leaves addr% B9057 + 0x1e50)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, hl2, hl3, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  have hlt4 := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hinv' := q7_quadKeep hlv hq hj hinv hl2 hlt4 hl3
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r25, r27, -⟩ := hr'
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(376, w (24 * qv m D g j 2)), (384, ip m (qv m D g j 0))]) :=
    SlotsAre.left (L' := [(304, _), (336, _)]) hsl
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots hsl0
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, v 25 (by decide), v 18 (by decide), r25, r18] at hc1
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc1; simpa using hc1
  simp only [SBool.eval, Bool.not_eq_true'] at hc2
  have hhi : D ≤ 2 * lR m D g := by have := (qwX_cond hlv hl28 s128 s120 hc2); simp at this; omega
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).1 hhi
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv' (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans r18) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

theorem B9057.leaf_1e50_2 : LeafGoal B9057.plan B9057.plan.cuts[201]! (B9057.plan.leaves addr% B9057 + 0x1e50)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, ⟨hinv, hs⟩, hl1, hl2, hl3, h10⟩, hr⟩ :=
    qwF_iff.mp hA
  have hl28 := lvLen hpre
  have hel := qwE_le hlv hq hj
  have hlt4 := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hinv' := q7_quadKeep hlv hq hj hinv hl2 hlt4 hl3
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r9, r18, r19, r21, r22, r23, r25, r27, -⟩ := hr'
  have hsl0 : SlotsAre mh (frame cfg m) (Qw.slots m g D j .qd ++ [(376, w (24 * qv m D g j 2)), (384, ip m (qv m D g j 0))]) :=
    SlotsAre.left (L' := [(304, _), (336, _)]) hsl
  obtain ⟨s104, s112, s120, s128, s296, s360, s368⟩ := qwE_slots hsl0
  have v : ∀ i < 32, (Sym.var i).eval (envF cfg m mh) = mh.reg (Fin.ofNat 32 i) := fun i hi => by
    rw [Sym.eval_var, envF_vars cfg m mh _ hi]
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, v 25 (by decide), v 18 (by decide), r25, r18] at hc1
  have hge : len m ≤ qv m D g j 4 := by
    rw [C10553.w_ult (by omega) (by omega)] at hc1; simpa using hc1
  simp only [SBool.eval] at hc2
  have hlo : 2 * lR m D g < D := (qwX_cond hlv hl28 s128 s120 hc2).1 rfl
  obtain ⟨w10, w128⟩ := (qwX_words hlv hl28 s128 s120 s296).2 hlo
  refine ⟨by simp, by dsimp only; unfold bQ; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have g10 : m'.reg (Fin.ofNat 32 10) = w (lS m D (2 * g)) := (Rotate.reg_at hm' 10).trans w10
  exit_intro
  all_goals dsimp only
  · exact he
  · exact qwX_tgt hpre he hst.1 hlv hq hge
      (qwX_slots hm' (by decide) hsl0 (by rfl) (lvU64Val hm' (by decide) (off := 128) rfl (by decide) w128))
      hinv' (hs.keep hst.2) g10 ((Rotate.reg_at hm' 18).trans r18) ((Rotate.reg_at hm' 22).trans s120)
  · have hlv2 := C10553.qwG_lvOk hlv hq
    unfold bQ bLx
    rw [qwE_slS hlv hl28 hsl0, show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, g10, lvToNat hlv2 hl28]
    have := C10553.log2_lS hlv
    have := lvLog2 hlv2 hl28
    simp only [prZ]
    omega

/-! ## The quad head `B9057+0x1afc` → `lt(items[c-1], items[a])` -/

/-- The quad head's symbolic words (10553's `sqN1 …` with this copy's registers: `numerator` in
`a0`, `numerator_step` in slot 128, `D` in `s6`, `decimal_step` in `s8`, `a` in `s9`). -/
def q7N1 : Sym := .bin .add (.var 10) (.init 0 128 8)
def q7C1 : Sym := .bin .sltu q7N1 (.var 22)
def q7B : Sym := .bin .add (.bin .add (.var 25) (.var 24)) (.bin .xor q7C1 (.lit 1))
def q7N2 : Sym := .bin .sub (.bin .add q7N1 (.init 0 128 8)) (.bin .and (.bin .add q7C1 (.lit 18446744073709551615)) (.var 22))
def q7C2 : Sym := .bin .sltu q7N2 (.var 22)
def q7C : Sym := .bin .add (.bin .add q7B (.var 24)) (.bin .xor q7C2 (.lit 1))
def q7N3 : Sym := .bin .sub (.bin .add q7N2 (.init 0 128 8)) (.bin .and (.bin .add q7C2 (.lit 18446744073709551615)) (.var 22))
def q7C3 : Sym := .bin .sltu q7N3 (.var 22)
def q7D : Sym := .bin .add (.bin .add q7C (.var 24)) (.bin .xor q7C3 (.lit 1))
def q7N4 : Sym := .bin .sub (.bin .add q7N3 (.init 0 128 8)) (.bin .and (.bin .add q7C3 (.lit 18446744073709551615)) (.var 22))
def q7C4 : Sym := .bin .sltu q7N4 (.var 22)
def q7E : Sym := .bin .add (.bin .add q7D (.var 24)) (.bin .xor q7C4 (.lit 1))

/-- The words of the quad head (10553's `quad_words`). -/
theorem q7_words {m mh : Machine} {g D j : Nat} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g))
    (hh : RegsAre mh (Qw.regs m g D j 0 0 0 .head)) :
    (Sym.bin .xor q7C1 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 0) ∧
    q7B.eval (envF cfg m mh) = w (qv m D g j 1) ∧
    (Sym.bin .xor q7C2 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 1) ∧
    q7C.eval (envF cfg m mh) = w (qv m D g j 2) ∧
    (Sym.bin .xor q7C3 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 2) ∧
    q7D.eval (envF cfg m mh) = w (qv m D g j 3) ∧
    q7N4.eval (envF cfg m mh) = w (qs7 m D g j) ∧
    q7C4.eval (envF cfg m mh) = qfl m D g j ∧
    (Sym.bin .xor q7C4 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 3) ∧
    q7E.eval (envF cfg m mh) = w (qv m D g j 4) := by
  simp only [Qw.regs, RegsAre] at hh
  obtain ⟨r10, r22, r24, r25, -⟩ := hh
  have hD := hlv.1
  have hD26 : D < 2 ^ 26 := by have := hlv.2.1; have := hlv.2.2.1; have := lvLen hpre; omega
  have hlR : lR m D g < D := numAt_lt hD _
  have hn : ∀ k, qn m D g j k < D := fun k => numAt_lt hD _
  have s0 := C10553.quad_succ (m := m) (g := g) (j := j) hD 0
  have s1 := C10553.quad_succ (m := m) (g := g) (j := j) hD 1
  have s2 := C10553.quad_succ (m := m) (g := g) (j := j) hD 2
  have s3 := C10553.quad_succ (m := m) (g := g) (j := j) hD 3
  simp only [show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) + 1 = 3 from rfl, show (3 : Nat) + 1 = 4 from rfl] at s0 s1 s2 s3
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have k0 := C10553.carry_step (hn 0) hlR hD26
  have k1 := C10553.carry_step (hn 1) hlR hD26
  have k2 := C10553.carry_step (hn 2) hlR hD26
  have fl : ∀ c : Prop, ∀ [Decidable c], w (if c then 1 else 0) ^^^ 1#64 = w (if c then 0 else 1) :=
    fun c _ => C10553.w_flip c
  have n1 : q7N1.eval (envF cfg m mh) = w (qn m D g j 0 + lR m D g) := by
    simp only [q7N1, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 10 (by decide), r10, s128, C10553.w_add]
  have c1 : q7C1.eval (envF cfg m mh) = w (if qn m D g j 0 + lR m D g < D then 1 else 0) := by
    simp only [q7C1, Sym.eval_bin, Sym.eval_var, BinOp.eval, n1, v 22 (by decide), r22]; exact k0.1
  have n2 : q7N2.eval (envF cfg m mh) = w (qn m D g j 1 + lR m D g) := by
    simp only [q7N2, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n1, c1, s128, v 22 (by decide), r22]
    rw [k0.2, s0.2]
  have c2 : q7C2.eval (envF cfg m mh) = w (if qn m D g j 1 + lR m D g < D then 1 else 0) := by
    simp only [q7C2, Sym.eval_bin, Sym.eval_var, BinOp.eval, n2, v 22 (by decide), r22]; exact k1.1
  have n3 : q7N3.eval (envF cfg m mh) = w (qn m D g j 2 + lR m D g) := by
    simp only [q7N3, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n2, c2, s128, v 22 (by decide), r22]
    rw [k1.2, s1.2]
  have c3 : q7C3.eval (envF cfg m mh) = w (if qn m D g j 2 + lR m D g < D then 1 else 0) := by
    simp only [q7C3, Sym.eval_bin, Sym.eval_var, BinOp.eval, n3, v 22 (by decide), r22]; exact k2.1
  have n4 : q7N4.eval (envF cfg m mh) = w (qs7 m D g j) := by
    simp only [q7N4, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, n3, c3, s128, v 22 (by decide), r22]
    rw [k2.2]; show _ = w (qn m D g j 3 + lR m D g); rw [s2.2]
  have c4 : q7C4.eval (envF cfg m mh) = qfl m D g j := by
    simp only [q7C4, Sym.eval_bin, Sym.eval_var, BinOp.eval, n4, v 22 (by decide), r22, qfl, qs7]
    have h3 := hn 3
    rw [C10553.w_ult (by omega) (by omega)]
    by_cases h : qn m D g j 3 + lR m D g < D <;> simp [h]
  have x4 : (Sym.bin .xor q7C4 (.lit 1)).eval (envF cfg m mh) = w (qf m D g j 3) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, c4, C10553.qf, qfl, qs7]; rw [C10553.w_ite01]; exact fl _
  have b : q7B.eval (envF cfg m mh) = w (qv m D g j 1) := by
    simp only [q7B, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, c1, v 24 (by decide),
      v 25 (by decide), r24, r25, fl, C10553.w_add, s0.1]
  have cc : q7C.eval (envF cfg m mh) = w (qv m D g j 2) := by
    simp only [q7C, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, b, c2, v 24 (by decide), r24, fl,
      C10553.w_add, s1.1]
  have dd : q7D.eval (envF cfg m mh) = w (qv m D g j 3) := by
    simp only [q7D, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, cc, c3, v 24 (by decide), r24, fl,
      C10553.w_add, s2.1]
  have ee : q7E.eval (envF cfg m mh) = w (qv m D g j 4) := by
    simp only [q7E, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, dd, c4, v 24 (by decide), r24,
      qfl, qs7]
    rw [C10553.w_ite01, fl, C10553.w_add, C10553.w_add, s3.1]
  refine ⟨?_, b, ?_, cc, ?_, dd, n4, c4, x4, ee⟩
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, c1, C10553.qf]; exact fl _
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, c2, C10553.qf]; exact fl _
  · simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, c3, C10553.qf]; exact fl _

theorem B9057.leaf_1afc_0 : LeafGoal B9057.plan B9057.plan.cuts[192]! (B9057.plan.leaves addr% B9057 + 0x1afc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, j, ai, bi, t, hpre, hpc, hcom, hlv, ⟨hq, hj⟩, hsl, ⟨Gc, hinv, hs⟩, hr⟩ := qwF_iff.mp hA
  have hl28 := lvLen hpre
  obtain ⟨hab, hbc, hcd, hde, hel, -⟩ := C10553.quad_bounds hlv hq hj
  have s128 : (Sym.init 0 128 8).eval (envF cfg m mh) = w (lR m D g) := lvSlot hsl (by simp [Qw.slots, qB, pwS0])
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = ptr m := lvSlot hsl (by simp [Qw.slots, qB, pwS0, lvBase])
  have s256 : (Sym.init 0 256 8).eval (envF cfg m mh) = pmk m 24 := lvSlot hsl (by simp [Qw.slots, qB, pwS0, lvBase])
  have hr0 : RegsAre mh (Qw.regs m g D j 0 0 0 .head) := hr
  obtain ⟨x1, wb, x2, wc, x3, wd, wn4, wc4, x4, we⟩ := q7_words hpre hlv s128 hr0
  have hr' := hr
  simp only [Qw.regs, RegsAre] at hr'
  obtain ⟨r10, r22, r24, r25, -⟩ := hr'
  have v25 : (Sym.var 25).eval (envF cfg m mh) = w (qv m D g j 0) := by
    rw [Sym.eval_var, envF_vars cfg m mh _ (by decide)]; exact r25
  have e24c : (Sym.bin .sub (.bin .sll q7C (.lit 5)) (.bin .sll q7C (.lit 3))).eval (envF cfg m mh) =
      w (24 * qv m D g j 2) := by
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, wc]; rw [w24 _ (by omega)]
  have e20 : (Sym.bin .add (.init 0 256 8) (.bin .sub (.bin .sll q7C (.lit 5)) (.bin .sll q7C (.lit 3)))).eval
      (envF cfg m mh) = ip m (qv m D g j 2 - 1) :=
    (q7_w24 s256 wc (by omega)).trans (q7_pmk (by omega) (by omega))
  have e9 : (Sym.bin .add (.init 0 248 8) (.bin .sub (.bin .sll (.var 25) (.lit 5))
      (.bin .sll (.var 25) (.lit 3)))).eval (envF cfg m mh) = ip m (qv m D g j 0) :=
    q7_w24 s248 v25 (by omega)
  refine ⟨by simp, by dsimp only; unfold bQh; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := lvStepF hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' : SlotsAre m' (frame cfg m) (Qw.slots m g D j .r1) :=
    SlotsAre.append (SlotsAre.append (lvSlotsKeep hm' (by decide) (by rfl) hsl)
      ⟨lvU64Val hm' (by decide) (off := 320) rfl (by decide) x4, lvU64Val hm' (by decide) (off := 328) rfl (by decide) x3,
        lvU64Val hm' (by decide) (off := 344) rfl (by decide) x2, lvU64Val hm' (by decide) (off := 352) rfl (by decide) x1,
        trivial⟩)
      ⟨lvU64Val hm' (by decide) (off := 376) rfl (by decide) e24c, trivial⟩
  have hs' : SliceIs cfg.E (len m) (ptr m) m' Gc := hs.keep hst.2
  have g1 : m'.reg 1 = w addr% B9057 + 0x1c08 := Rotate.reg_at hm' 1
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (qv m D g j 2 - 1)) := (Rotate.reg_at hm' 10).trans e20
  have g11 : m'.reg 11 = ptr m + w (cfg.E * qv m D g j 0) := (Rotate.reg_at hm' 11).trans e9
  have hk : RegsAre m' (Qw.regs m g D j ai bi t .r1) := by
    simp only [Qw.regs, RegsAre]
    exact ⟨(Rotate.reg_at hm' 9).trans e9, (Rotate.reg_at hm' 18).trans wc, (Rotate.reg_at hm' 19).trans s256,
      (Rotate.reg_at hm' 20).trans e20, (Rotate.reg_at hm' 21).trans wn4, (Rotate.reg_at hm' 22).trans wb,
      (Rotate.reg_at hm' 23).trans wc4, (Rotate.reg_at hm' 24).trans s248, (Rotate.reg_at hm' 25).trans we,
      (Rotate.reg_at hm' 26).trans r25, (Rotate.reg_at hm' 27).trans wd, trivial⟩
  have e1 : qv m D g j 2 - 1 < len m := by omega
  have e0 : qv m D g j 0 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' e1 e0 (by omega) g10 g11 (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals obtain ⟨hcom'', hs'', h10', hpc'', hcs⟩ := call_post hpre hst.1 hs' e1 e0 g10 g11 hpost
  all_goals have hfk := frame_call hpre hst.1 hpost
  all_goals have hsl'' := slots_frame hfk (by simp [Qw.slots, qG, qB, pwS0, lvBase]) hsl'
  all_goals have hk'' := qRegsSaved hcs (by simp [Qw.regs]) hk
  · rw [hpc'', g1]; decide
  · exact qwF_iff.mpr ⟨g, D, j, ai, bi, t, hpre, by rw [hpc'', g1]; decide, hcom'', hlv, ⟨hq, hj⟩, hsl'',
      ⟨Gc, ⟨hinv, hs''⟩, h10'⟩, hk''⟩
  · have hk3 := hk''
    simp only [Qw.regs, RegsAre] at hk3
    obtain ⟨-, -, -, -, -, -, -, -, q25, -⟩ := hk3
    unfold bQ bQh prZ iR slS
    rw [MergeInPlace.u64_frame (SlotsAre.get hsl'' (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      MergeInPlace.u64_frame (SlotsAre.get hsl (off := 112) (v := w (lS m D g)) (by simp [Qw.slots, qG, qB, pwS0])),
      q25, r25]
    simp only [ltC, AeLessThan.bound, w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
