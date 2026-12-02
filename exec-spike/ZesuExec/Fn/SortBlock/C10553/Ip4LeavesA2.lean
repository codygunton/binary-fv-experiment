import ZesuExec.Fn.SortBlock.C10553.Ip4LeavesA

/-!
# `sort.block.block__anon_10553`: the insertion sort's byte swap, its ends (S28)

`B10553+0x575c` with the swap's last byte done: the next inner step (`insIn_swap`, `B10553+0x5720`), or
the element at the range's start: the next outer element (`insAt_next`, `B10553+0x5700`) or the end
of the sort (`ins_end`, `B10553+0x5784`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-- `w x = 0` for a small `x`. -/
theorem w_eq_zero {x : Nat} (hx : x < 2 ^ 64) : w x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [w, BitVec.toNat_ofNat] at this; simpa [Nat.mod_eq_of_lt hx] using this
  · rintro rfl; rfl

/-- The swap's last byte: `k = 103`, the items with the two elements exchanged. -/
theorem isw_last {m mh m' : Machine} {lS : SState} {g D s a b k : Nat} {Gc Gi : Nat → Nat → Byte}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hlv : LvOk m g D) (hip : Ip4Ok m g D s)
    (hins : InsIn cfg.E cfg.key Gc Gi (iBs m D g s) (iN m D g s) a b) (hb1 : 1 ≤ b)
    (hsI : ItIs m mh (xchB (iBs m D g s + b - 1) (iBs m D g s + b) k Gi)) (hk : k < 104)
    (hsl : SlotsAre mh (frame cfg m) (Ip4.slots m g D s a b .isw))
    (r11 : mh.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + k))
    (hk3 : k = 103)
    (hm' : Match (envWd cfg 11 0 1 m mh) lS m') (hr : lS.regions.length = 2)
    (hw0 : lS.mem.filter (fun x => x.r == 0) = swapWd2 1) (hkeep : noCover lS.mem 1 (savedOffs cfg) = true)
    (hw1 : (lS.mem.all fun x => x.r != 1) = true)
    (hso : SameOutside (InWritable (envWd cfg 11 0 1 m mh) (SWd cfg 11 0 1)) mh m')
    (h2 : lS.reg 2 = .ptr 1 0) (h8 : lS.reg 8 = .ptr 1 54800) :
    Common cfg m m' ∧ ItIs m m' (xchB (iBs m D g s + b - 1) (iBs m D g s + b) cfg.E Gi) ∧
      SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .isw) := by
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hin := hins.2.2.2.2.2
  have hd : iBs m D g s + b - (iBs m D g s + b - 1) = 1 := by omega
  have hji := hins.2.2.2.2.1
  have hsp := wd_sp hcom hm' h2 h8
  have hst := stepWd2 (r := 11) (off := 0) (a := iBs m D g s + b - 1) (b := iBs m D g s + b) (k := k) (G := Gi)
    hpre hcom (by omega) (by omega) (by rw [cfgE]; exact hk) hsI (by rw [r11]; simp [cfgE]) (by rw [hd]; exact hm') hr
    (by rw [hd]; exact hw0) hkeep (by rw [hd]; exact hso) hsp.1 hsp.2
  have hfk := frame_keepWd hpre hcom hm' hr hw1
  refine ⟨hst.1, ?_, slots_keep_frame hfk (by rfl) hsl⟩
  have e : k + 1 = cfg.E := by rw [cfgE]; omega
  rw [← e]; exact hst.2

theorem B10553.leaf_575c_1 : LeafGoal B10553.plan B10553.plan.cuts[256]! (B10553.plan.leaves addr% B10553 + 0x575c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hb1, hlt, hsI, hk⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = ip m (iBs m D g s + b) := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + k) :=
    regsAre_get hr (by simp [Ip4.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (a - b) := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = ip m (iBs m D g s + b - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (b - 1) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.eval, envWd, entryEnv, Env.base, List.getD_cons_zero,
    beq_iff_eq, BitVec.ofInt_ofNat, BitVec.sub_zero, BitVec.add_zero] at c1
  rw [r11, r10, ip] at c1
  have hmul : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
    rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
  have hk1 := step_eq rfl c1 (by omega) (by omega)
  have hk3 : k = 103 := by omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval, envWd, entryEnv, bne_iff_ne, ne_eq, r26] at c2
  have hb2 : b - 1 ≠ 0 := fun h0 => c2 ((w_eq_zero (by omega)).mpr h0)
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := isw_last hpre hcom hlv hip hins hb1 hsI hk hsl r11 hk3 hm' rfl rfl (by decide)
    (by decide) hso rfl rfl
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a (b - 1) .ij) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  have hkr : ∀ r ∈ [9, 10, 18, 19, 20, 21, 22, 24, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have g23 : m'.reg (Fin.ofNat 32 23) = w (a - (b - 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
    show (Sym.bin .add (.var 23) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envWd_vars cfg 11 0 1 m mh 23 (by decide), r23]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]; congr 1; omega
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (iBs m D g s + (b - 1) - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]
    show (Sym.bin .add (.var 25) (.lit 18446744073709551512)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, envWd_vars cfg 11 0 1 m mh 25 (by decide), r25, ip]
    rw [ip_pred _ (by omega)]; congr 3; omega
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a (b - 1) c d 0 .ij) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q19, q20, q21, q22, -, -, -, q24, -, q26, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20, (hkr 21 (by simp)).trans q21,
      (hkr 22 (by simp)).trans q22, g23, (hkr 24 (by simp)).trans q24, g25, (hkr 26 (by simp)).trans q26,
      trivial⟩
  rw [regsAre_append] at hR'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b - 1, c, d, 0, hpre, he, hc', hlv, hip, hsl'',
      ⟨G1, Gc, _, hend, insIn_swap hins (by omega) hlt, hs', by omega⟩, hR'.1, hR'.2⟩
  · simp only [bI4, bIs]
    have q19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
    have q21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
    have t0 : rg mh 10 - rg mh 11 = 104 - k := by
      unfold rg; rw [r10, r11, ipk_toNat hpre (e := iBs m D g s + b - 1) (by omega) (by omega)]
      rw [show ip m (iBs m D g s + b) = ptr m + w (104 * (iBs m D g s + b) + 0) by simp [ip],
        ipk_toNat hpre (e := iBs m D g s + b) (by omega) (by decide)]
      omega
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, t0,
      rg_of ((hkr 19 (by simp)).trans q19) (by omega), rg_of ((hkr 21 (by simp)).trans q21) (by omega),
      rg_of ((hkr 26 (by simp)).trans r26) (by omega), rg_of q19 (by omega), rg_of q21 (by omega),
      rg_of r26 (by omega)]
    omega

theorem B10553.leaf_575c_2 : LeafGoal B10553.plan B10553.plan.cuts[256]! (B10553.plan.leaves addr% B10553 + 0x575c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hb1, hlt, hsI, hk⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = ip m (iBs m D g s + b) := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + k) :=
    regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (b - 1) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.eval, envWd, entryEnv, Env.base, List.getD_cons_zero,
    beq_iff_eq, BitVec.ofInt_ofNat, BitVec.sub_zero, BitVec.add_zero] at c1
  rw [r11, r10, ip] at c1
  have hmul : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
    rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
  have hk1 := step_eq rfl c1 (by omega) (by omega)
  have hk3 : k = 103 := by omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval, envWd, entryEnv, beq_iff_eq, r26] at c2
  have hb2 : b = 1 := by have := (w_eq_zero (by omega)).mp c2; omega
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envWd_vars cfg 11 0 1 m mh 21 (by decide), envWd_vars cfg 11 0 1 m mh 19 (by decide), r21, r19,
    beq_iff_eq] at c3
  have han : a + 1 = iN m D g s := w_add_eq (y := 1) c3 (by omega) (by decide) (by omega)
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := isw_last hpre hcom hlv hip hins hb1 hsI hk hsl r11 hk3 hm' rfl rfl (by decide)
    (by decide) hso rfl rfl
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .rd0) :=
    slots_sub hsl' (by intro p hp; simp only [Ip4.slots] at hp ⊢; exact List.mem_append_left _ hp)
  have hBR' := bBR_of hsl'' hpre hlv hip
  have hsw := insIn_swap hins (by omega) hlt
  have hins' := insAt_next hsw (.inl (by omega))
  rw [han] at hins'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hc', hlv, hip, hsl'',
      ⟨_, ins_end hpre hlv hip hend hins', hs'⟩, ?_, trivial⟩
    have hb' := hb
    simp only [pwBase, RegsAre] at hb' ⊢
    obtain ⟨r9, r18, r27, -⟩ := hb'
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  · simp only [bI4, bIs]
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2]
    omega

theorem B10553.leaf_575c_3 : LeafGoal B10553.plan B10553.plan.cuts[256]! (B10553.plan.leaves addr% B10553 + 0x575c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hb1, hlt, hsI, hk⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have r10 : mh.reg (Fin.ofNat 32 10) = ip m (iBs m D g s + b) := regsAre_get hr (by simp [Ip4.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + k) :=
    regsAre_get hr (by simp [Ip4.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (a - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (iBs m D g s + a - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (b - 1) := regsAre_get hr (by simp [Ip4.regs])
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.eval, envWd, entryEnv, Env.base, List.getD_cons_zero,
    beq_iff_eq, BitVec.ofInt_ofNat, BitVec.sub_zero, BitVec.add_zero] at c1
  rw [r11, r10, ip] at c1
  have hmul : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
    rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
  have hk1 := step_eq rfl c1 (by omega) (by omega)
  have hk3 : k = 103 := by omega
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval, envWd, entryEnv, beq_iff_eq, r26] at c2
  have hb2 : b = 1 := by have := (w_eq_zero (by omega)).mp c2; omega
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envWd_vars cfg 11 0 1 m mh 21 (by decide), envWd_vars cfg 11 0 1 m mh 19 (by decide), r21, r19,
    bne_iff_ne, ne_eq] at c3
  have han : a + 1 ≠ iN m D g s := fun he => c3 (by rw [← he, ← w_add])
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hc', hs', hsl'⟩ := isw_last hpre hcom hlv hip hins hb1 hsI hk hsl r11 hk3 hm' rfl rfl (by decide)
    (by decide) hso rfl rfl
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s (a + 1) b .ih) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  have hsw := insIn_swap hins (by omega) hlt
  have hins' := insAt_next hsw (.inl (by omega))
  have v : ∀ i < 32, (envWd cfg 11 0 1 m mh).vars i = mh.reg (Fin.ofNat 32 i) := envWd_vars cfg 11 0 1 m mh
  have g20 : m'.reg (Fin.ofNat 32 20) = w (a + 1 - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 20]
    show (Sym.bin .add (.var 20) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 20 (by decide), r20]
    rw [show (BitVec.ofNat 64 1) = w 1 from rfl, w_add]; congr 1; omega
  have g21 : m'.reg (Fin.ofNat 32 21) = w (a + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.var 21) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21]
    rw [show (BitVec.ofNat 64 1) = w 1 from rfl, w_add]
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (iBs m D g s + (a + 1) - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 22) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), r22, ip]
    rw [show (BitVec.ofNat 64 104) = w 104 from rfl, BitVec.add_assoc, w_add]; congr 2; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a + 1, b, c, d, k, hpre, he, hc', hlv, hip, hsl'',
      ⟨G1, Gc, _, hend, hins', hs', by omega, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, g20, g21, g22, trivial⟩
  · simp only [bI4, bIs]
    have t0 : rg mh 10 - rg mh 11 = 104 - k := by
      unfold rg; rw [r10, r11, ipk_toNat hpre (e := iBs m D g s + b - 1) (by omega) (by omega)]
      rw [show ip m (iBs m D g s + b) = ptr m + w (104 * (iBs m D g s + b) + 0) by simp [ip],
        ipk_toNat hpre (e := iBs m D g s + b) (by omega) (by decide)]
      omega
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, t0, rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19) (by omega),
      rg_of g21 (by omega), rg_of r19 (by omega), rg_of r21 (by omega), rg_of r26 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
