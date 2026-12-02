import ZesuExec.Fn.SortBlock.C10553.Ip4Lib

/-!
# `sort.block.block__anon_10553`: the in-place level's last phase, insertion sort leaves (S28)

`sort.insertion(items[bs..F])`: the outer head `B10553+0x5700` → the inner head `B10553+0x5720`
(`insIn_start`); the inner head → the comparator → `B10553+0x5740`; its outcomes (next outer
element `insAt_next`, the byte swap `B10553+0x575c`), the swap's bytes (`stepWd2`) and its end
(`insIn_swap`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy Inv)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

theorem B10553.leaf_5700_0 : LeafGoal B10553.plan B10553.plan.cuts[253]! (B10553.plan.leaves addr% B10553 + 0x5700)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hsI, ha1, han⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hr' := hr
  simp only [Ip4.regs, RegsAre] at hr'
  obtain ⟨r19, r20, r21, r22, -⟩ := hr'
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have hBR := bBR_of hsl hpre hlv hip
  have q19 := rg_of r19 (by omega)
  have q21 := rg_of r21 (by omega)
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have s224 : (Sym.init 0 224 8).eval (envF cfg m mh) = w (104 * (iBs m D g s + 1)) :=
    slot_init hsl (by simp [Ip4.slots])
  have g23 : m'.reg (Fin.ofNat 32 23) = w (a - a) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23, Nat.sub_self]; rfl
  have g24 : m'.reg (Fin.ofNat 32 24) = w (104 * (iBs m D g s + a)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    show (Sym.bin .add (.init 0 224 8) (.bin .mul (.var 20) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s224, v 20 (by decide), v 27 (by decide), r20, r27,
      w_mul, w_add]
    congr 1; rw [Nat.mul_comm (a - 1)]; omega
  have g25 : m'.reg (Fin.ofNat 32 25) = ip m (iBs m D g s + a - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g26 : m'.reg (Fin.ofNat 32 26) = w a := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a a .ij) := by
    simpa [Ip4.slots] using hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, a, c, d, k, hpre, he, hst.1, hlv, hip, hsl'', ?_, ?_, ?_⟩
    · exact ⟨G1, Gc, Gi, hend, insIn_start hins han, hsI.keep hst.2, ha1⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append]
      exact ⟨(hkr 19 (by simp)).trans r19, (hkr 20 (by simp)).trans r20, (hkr 21 (by simp)).trans r21,
        (hkr 22 (by simp)).trans r22, g23, g24, g25, g26, trivial⟩
  · simp only [bI4, bIs]
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, rg_of ((hkr 19 (by simp)).trans r19) (by omega),
      rg_of ((hkr 21 (by simp)).trans r21) (by omega), rg_of g26 (by omega), q19, q21]
    have : a ≤ 2 ^ 15 := by omega
    have : iN m D g s - a ≥ 1 := by omega
    have h2 : 2 ^ 26 * (iN m D g s - a) = 2 ^ 11 * (2 ^ 15 * (iN m D g s - 1 - a)) + 2 ^ 26 := by
      rw [show iN m D g s - a = (iN m D g s - 1 - a) + 1 by omega, Nat.mul_add, ← Nat.mul_assoc]
    omega

/-- `p + 104·x - 104` for `x ≥ 1`. -/
theorem ip_pred (p : Word) {x : Nat} (hx : 1 ≤ x) :
    p + w (104 * x) + BitVec.ofNat 64 18446744073709551512 = p + w (104 * (x - 1)) := by
  rw [show 104 * x = 104 * (x - 1) + 104 by omega, ← w_add, BitVec.add_assoc, BitVec.add_assoc,
    show w 104 + BitVec.ofNat 64 18446744073709551512 = 0 by decide]
  simp

theorem B10553.leaf_5720_0 : LeafGoal B10553.plan B10553.plan.cuts[254]! (B10553.plan.leaves addr% B10553 + 0x5720)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hsI, hb1⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have r26 : mh.reg (Fin.ofNat 32 26) = w b := regsAre_get hr (by simp [Ip4.regs])
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hs' : ItIs m m' Gi := hsI.keep hst.2
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have s368 : (Sym.init 0 368 8).eval (envF cfg m mh) = ip m (iBs m D g s) :=
    slot_init hsl (by simp [Ip4.slots])
  have e10 : (Sym.bin .add (.init 0 368 8) (.bin .mul (.var 26) (.var 27))).eval (envF cfg m mh) =
      ptr m + w (cfg.E * (iBs m D g s + b)) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, s368, v 26 (by decide), v 27 (by decide), r26, r27,
      ptr_mul, ip, add_w_add, cfgE, Nat.mul_add]
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x5740 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (iBs m D g s + b)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]; exact e10
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (iBs m D g s + b - 1)) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (Sym.bin .add (.init 0 368 8) (.bin .mul (.var 26) (.var 27)))
      (.lit 18446744073709551512)).eval _ = _
    rw [Sym.eval_bin, e10, Sym.eval_lit]; simp only [BinOp.eval, cfgE]; exact ip_pred _ (by omega)
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr''
    rw [ZesuExec.Fn.Rotate.reg_at hm' r (by simp at hr''; omega)]
    simp at hr''
    rcases hr'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d k .ij) := by
    rw [regsAre_append]
    refine ⟨regs_sub (L := pwBase m) ?_ (fun _ h => h), regs_sub (L := Ip4.regs m g D s a b c d k .ij) ?_ (fun _ h => h)⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(hkr 9 (by simp)).trans r9, (hkr 18 (by simp)).trans r18, (hkr 27 (by simp)).trans r27, trivial⟩
    · have := hr
      simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this ⊢
      obtain ⟨q19, q20, q21, q22, q23, q24, q25, q26, -⟩ := this
      exact ⟨(hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20, (hkr 21 (by simp)).trans q21,
        (hkr 22 (by simp)).trans q22, (hkr 23 (by simp)).trans q23, (hkr 24 (by simp)).trans q24,
        (hkr 25 (by simp)).trans q25, (hkr 26 (by simp)).trans q26, trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hs' (by omega) (by omega) (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hs' (e1 := iBs m D g s + b) (e0 := iBs m D g s + b - 1) (by omega) (by omega) g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hR'' := regsW_call hq'.2.2.2.2 rfl hR'
    rw [regsAre_append] at hR''
    exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre,
      by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide,
      hq'.1, hlv, hip, slotsW_call hpre hst.1 hpost hsl' rfl,
      ⟨G1, Gc, Gi, hend, hins, hq'.2.1, hb1, hq'.2.2.1⟩, hR''.1, hR''.2⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hBR'' := bBR_of (ph := .ir) (a := a) (b := b) hsl'' hpre hlv hip
    have hR'' := regsW_call hq'.2.2.2.2 rfl hR'
    simp only [bI4, bIs, ltC, BaLessThan.bound]
    rw [hBR''.1, hBR''.2, hBR.1, hBR.2]
    have p19 : m''.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hR'' (by simp [Ip4.regs])
    have p21 : m''.reg (Fin.ofNat 32 21) = w a := regsAre_get hR'' (by simp [Ip4.regs])
    have p26 : m''.reg (Fin.ofNat 32 26) = w b := regsAre_get hR'' (by simp [Ip4.regs])
    have q19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
    have q21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
    rw [rg_of p19 (by omega), rg_of p21 (by omega), rg_of p26 (by omega), rg_of q19 (by omega),
      rg_of q21 (by omega), rg_of r26 (by omega)]
    omega

/-! ## The insertion sort's end -/

/-- `buffer2` sorted: the redistribution's base. -/
theorem ins_end {m : Machine} {g D s : Nat} {G1 Gc Gi : Nat → Nat → Byte} (hpre : Pre cfg m)
    (hlv : LvOk m g D) (hip : Ip4Ok m g D s) (hend : IpEnd m D g s G1 Gc)
    (hi : InsAt cfg.E cfg.key Gc Gi (iBs m D g s) (iN m D g s) (iN m D g s)) : RdB m D g s Gi := by
  obtain ⟨J, hG1, hp, hJ, hJD⟩ := hend
  have hz := ip_sizes hpre hlv hip
  exact ins_done (lv_sR hlv) hlv.2.2.2.2.1 (lv_two_le hlv).1 hG1 hp hJ hJD ipBuf_le_find
    (by simp only [lv, Nat.one_mul]; exact hz.2.2.1) hi

/-- A byte address of the items as a number. -/
theorem ipk_toNat {m : Machine} (hpre : Pre cfg m) {e k : Nat} (he : e < len m) (hk : k ≤ 104) :
    (ptr m + w (104 * e + k)).toNat = (ptr m).toNat + (104 * e + k) := by
  have := pre_hfit hpre
  have : 104 * (e + 1) ≤ 104 * len m := Nat.mul_le_mul_left _ he
  exact toNat_add_ofNat (by simp only [cfgE] at *; omega)

/-- `w x + w y = w z` (no wrap) as numbers. -/
theorem w_add_eq {x y z : Nat} (h : w x + w y = w z) (hx : x < 2 ^ 62) (hy : y < 2 ^ 62) (hz : z < 2 ^ 62) :
    x + y = z := by
  have := congrArg BitVec.toNat h
  simp only [w, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega

/-- `p + (104·x + y·(-104))` is `&items[x - y]`. -/
theorem ip_back (p : Word) {x y : Nat} (hy : y ≤ x) (hx : 104 * x < 2 ^ 62) :
    p + (w (104 * x) + w y * w (2 ^ 64 - 104)) = p + w (104 * (x - y)) := by
  rw [show w (2 ^ 64 - 104) = -w 104 by decide, BitVec.mul_neg, w_mul, ← BitVec.sub_eq_add_neg,
    w_sub (by have := Nat.mul_le_mul_left 104 hy; omega) (by omega), Nat.mul_comm y 104, Nat.mul_sub]

/-- `w (b + 1) - 1`. -/
theorem w_pred {b : Nat} (hb : 1 ≤ b) : w b + BitVec.ofNat 64 18446744073709551615 = w (b - 1) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [← w_add, BitVec.add_assoc, show w 1 + BitVec.ofNat 64 18446744073709551615 = 0 by decide]
  simp

theorem B10553.leaf_5740_0 : LeafGoal B10553.plan B10553.plan.cuts[255]! (B10553.plan.leaves addr% B10553 + 0x5740)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hsI, hb1, h10⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w b := regsAre_get hr (by simp [Ip4.regs])
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide),
    v 19 (by decide), r21, r19, beq_iff_eq] at c2
  have han : a + 1 = iN m D g s := w_add_eq (y := 1) c2 (by omega) (by decide) (by omega)
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hins' := insAt_next hins (.inr hlt)
  rw [han] at hins'
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .rd0) :=
    slots_sub hsl' (by intro p hp; simp only [Ip4.slots] at hp ⊢; exact List.mem_append_left _ hp)
  have hBR' := bBR_of hsl'' hpre hlv hip
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl'',
      ⟨Gi, ins_end hpre hlv hip hend hins', hsI.keep hst.2⟩, ?_, trivial⟩
    have hb' := hb
    simp only [pwBase, RegsAre] at hb' ⊢
    obtain ⟨r9, r18, r27, -⟩ := hb'
    exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
      (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
  · simp only [bI4, bIs]
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2]
    omega

theorem B10553.leaf_5740_1 : LeafGoal B10553.plan B10553.plan.cuts[255]! (B10553.plan.leaves addr% B10553 + 0x5740)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hsI, hb1, h10⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (a - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (iBs m D g s + a - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w b := regsAre_get hr (by simp [Ip4.regs])
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide),
    v 19 (by decide), r21, r19, bne_iff_ne, ne_eq] at c2
  have han : a + 1 ≠ iN m D g s := fun he => c2 (by rw [← he, ← w_add])
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hins' := insAt_next hins (.inr hlt)
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s (a + 1) b .ih) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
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
  · refine ip4F_iff.mpr ⟨g, D, s, a + 1, b, c, d, k, hpre, he, hst.1, hlv, hip, hsl'',
      ⟨G1, Gc, Gi, hend, hins', hsI.keep hst.2, by omega, by omega⟩, ?_, ?_⟩
    · have hb' := hb
      simp only [pwBase, RegsAre] at hb' ⊢
      obtain ⟨r9, r18, r27, -⟩ := hb'
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · simp only [Ip4.regs, RegsAre]
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19, g20, g21, g22, trivial⟩
  · simp only [bI4, bIs]
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 19).trans r19) (by omega),
      rg_of g21 (by omega), rg_of r19 (by omega), rg_of r21 (by omega), rg_of r26 (by omega)]
    omega

theorem B10553.leaf_5740_2 : LeafGoal B10553.plan B10553.plan.cuts[255]! (B10553.plan.leaves addr% B10553 + 0x5740)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, k, hpre, hpc, hcom, hlv, hip, hsl, hP, hb, hr⟩ := ip4F_iff.mp hA
  simp only [Ip4.P] at hP
  obtain ⟨G1, Gc, Gi, hend, hins, hsI, hb1, h10⟩ := hP
  have hz := ip_sizes hpre hlv hip
  have hn : iN m D g s = iF4 m D g s - iBs m D g s := rfl
  have hji := hins.2.2.2.2.1
  have hin := hins.2.2.2.2.2
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hb' := hb
  simp only [pwBase, RegsAre] at hb'
  obtain ⟨r9, r18, r27, -⟩ := hb'
  have r23 : mh.reg (Fin.ofNat 32 23) = w (a - b) := regsAre_get hr (by simp [Ip4.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (104 * (iBs m D g s + a)) := regsAre_get hr (by simp [Ip4.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = ip m (iBs m D g s + b - 1) := regsAre_get hr (by simp [Ip4.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w b := regsAre_get hr (by simp [Ip4.regs])
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc _ List.mem_cons_self)
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl'' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .isw) := hsl'
  have hBR' := bBR_of hsl'' hpre hlv hip
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (iBs m D g s + b) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .add (.var 24) (.bin .mul (.var 23) (.var 18)))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 24 (by decide), v 23 (by decide),
      v 18 (by decide), r9, r24, r23, r18, ip]
    rw [show ptr m + w 0 = ptr m by simp, ip_back _ (by omega) (by omega)]; congr 2; omega
  have g11 : m'.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]; show (Sym.var 25).eval _ = _
    rw [Sym.eval_var, v 25 (by decide), r25, Nat.add_zero]
  have g26 : m'.reg (Fin.ofNat 32 26) = w (b - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 26) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 26 (by decide), r26]
    exact w_pred (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ip4F_iff.mpr ⟨g, D, s, a, b, c, d, 0, hpre, he, hst.1, hlv, hip, hsl'',
      ⟨G1, Gc, Gi, hend, hins, hb1, hlt, by rw [xchB_zero]; exact hsI.keep hst.2, by decide⟩, ?_, ?_⟩
    · simp only [pwBase, RegsAre]
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9, (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18,
        (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27, trivial⟩
    · have := hr
      simp only [Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this ⊢
      obtain ⟨q19, q20, q21, q22, -⟩ := this
      exact ⟨(ZesuExec.Fn.Rotate.reg_at hm' 19).trans q19, (ZesuExec.Fn.Rotate.reg_at hm' 20).trans q20,
        (ZesuExec.Fn.Rotate.reg_at hm' 21).trans q21, (ZesuExec.Fn.Rotate.reg_at hm' 22).trans q22,
        g10, g11, (ZesuExec.Fn.Rotate.reg_at hm' 23).trans r23, (ZesuExec.Fn.Rotate.reg_at hm' 24).trans r24,
        (ZesuExec.Fn.Rotate.reg_at hm' 25).trans r25, g26, trivial⟩
  · simp only [bI4, bIs]
    have q19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
    have q21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
    have t10 : rg m' 10 - rg m' 11 = 104 := by
      unfold rg; rw [g10, g11, ipk_toNat hpre (e := iBs m D g s + b - 1) (by omega) (by decide)]
      rw [show ip m (iBs m D g s + b) = ptr m + w (104 * (iBs m D g s + b) + 0) by simp [ip],
        ipk_toNat hpre (e := iBs m D g s + b) (by omega) (by decide)]
      have : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
        rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
      omega
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, t10,
      rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 19).trans q19) (by omega),
      rg_of ((ZesuExec.Fn.Rotate.reg_at hm' 21).trans q21) (by omega), rg_of g26 (by omega),
      rg_of q19 (by omega), rg_of q21 (by omega), rg_of r26 (by omega)]
    omega

/-! ## The byte swap `B10553+0x575c` -/

/-- The swap loop's registers after a run: `sp`, `s0` from the frame region. -/
theorem wd_sp {m mh m' : Machine} {lS : SState} (hc : Common cfg m mh)
    (hm : Match (envWd cfg 11 0 1 m mh) lS m') (h2 : lS.reg 2 = .ptr 1 0) (h8 : lS.reg 8 = .ptr 1 54800) :
    m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  constructor
  · rw [show m'.reg 2 = m'.reg (Fin.ofNat 32 2) from rfl, ZesuExec.Fn.Rotate.reg_at hm 2, h2]
    simp [Sym.eval, envWd, entryEnv, Env.base, hc.2.1]
  · rw [show m'.reg 8 = m'.reg (Fin.ofNat 32 8) from rfl, ZesuExec.Fn.Rotate.reg_at hm 8, h8]
    simp only [Sym.eval_ptr, envWd, entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
    rw [show mh.reg 8 = m.reg 2 from hc.2.2.1]; unfold frame
    exact ofInt_cancel _ 54800

theorem B10553.leaf_575c_0 : LeafGoal B10553.plan B10553.plan.cuts[256]! (B10553.plan.leaves addr% B10553 + 0x575c)[0]! := by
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
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval, BinOp.eval, envWd, entryEnv, Env.base, List.getD_cons_zero,
    bne_iff_ne, ne_eq, BitVec.ofInt_ofNat, BitVec.sub_zero, BitVec.add_zero] at c1
  rw [r11, r10, ip] at c1
  have hk1 : 104 * (iBs m D g s + b - 1) + k + 1 ≠ 104 * (iBs m D g s + b) := step_ne rfl c1
  have hk' : k + 1 < 104 := by
    have : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
      rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
    omega
  have hBR := bBR_of hsl hpre hlv hip
  refine ⟨by simp, by dsimp only; simp only [bI4, bIs]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hd : iBs m D g s + b - (iBs m D g s + b - 1) = 1 := by omega
  have hsp := wd_sp hcom hm' rfl rfl
  have hst := stepWd2 (r := 11) (off := 0) (a := iBs m D g s + b - 1) (b := iBs m D g s + b) (k := k) (G := Gi)
    hpre hcom (by omega) (by omega) hk hsI (by rw [r11]; simp [cfgE]) (by rw [hd]; exact hm') rfl
    (by rw [hd]; rfl) (by decide) (by rw [hd]; exact hso) hsp.1 hsp.2
  have hfk := frame_keepWd hpre hcom hm' rfl (by decide)
  have hsl' : SlotsAre m' (frame cfg m) (Ip4.slots m g D s a b .isw) := slots_keep_frame hfk (by rfl) hsl
  have hBR' := bBR_of hsl' hpre hlv hip
  have g11 : m'.reg (Fin.ofNat 32 11) = ptr m + w (104 * (iBs m D g s + b - 1) + (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 1).eval _ = _
    have hb0 : (envWd cfg 11 0 1 m mh).base 0 = mh.reg (Fin.ofNat 32 11) := by
      simp [envWd, entryEnv, Env.base]
    simp only [Sym.eval_ptr, hb0, r11]
    rw [show BitVec.ofInt 64 1 = w 1 from rfl, add_w_add, Nat.add_assoc]
  have hkr : ∀ r ∈ [9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) :=
    ZesuExec.Fn.Rotate.keeps_of hm' (ZesuExec.Fn.Rotate.entryEnv_vars_lt _ _) (by decide)
  have hR' : RegsAre m' (pwBase m ++ Ip4.regs m g D s a b c d (k + 1) .isw) := by
    have := hr
    have hb' := hb
    simp only [pwBase, Ip4.regs, RegsAre, List.cons_append, List.nil_append] at this hb' ⊢
    obtain ⟨q9, q18, q27, -⟩ := hb'
    obtain ⟨q19, q20, q21, q22, q10, -, q23, q24, q25, q26, -⟩ := this
    exact ⟨(hkr 9 (by simp)).trans q9, (hkr 18 (by simp)).trans q18, (hkr 27 (by simp)).trans q27,
      (hkr 19 (by simp)).trans q19, (hkr 20 (by simp)).trans q20, (hkr 21 (by simp)).trans q21,
      (hkr 22 (by simp)).trans q22, (hkr 10 (by simp)).trans q10, g11, (hkr 23 (by simp)).trans q23,
      (hkr 24 (by simp)).trans q24, (hkr 25 (by simp)).trans q25, (hkr 26 (by simp)).trans q26, trivial⟩
  rw [regsAre_append] at hR'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ip4F_iff.mpr ⟨g, D, s, a, b, c, d, k + 1, hpre, he, hst.1, hlv, hip, hsl',
      ⟨G1, Gc, Gi, hend, hins, hb1, hlt, hst.2, hk'⟩, hR'.1, hR'.2⟩
  · simp only [bI4, bIs]
    have q19 : mh.reg (Fin.ofNat 32 19) = w (iN m D g s) := regsAre_get hr (by simp [Ip4.regs])
    have q21 : mh.reg (Fin.ofNat 32 21) = w a := regsAre_get hr (by simp [Ip4.regs])
    have q26 : mh.reg (Fin.ofNat 32 26) = w (b - 1) := regsAre_get hr (by simp [Ip4.regs])
    have t0 : rg mh 10 - rg mh 11 = 104 - k := by
      unfold rg; rw [r10, r11, ipk_toNat hpre (e := iBs m D g s + b - 1) (by omega) (by omega)]
      rw [show ip m (iBs m D g s + b) = ptr m + w (104 * (iBs m D g s + b) + 0) by simp [ip],
        ipk_toNat hpre (e := iBs m D g s + b) (by omega) (by decide)]
      have : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
        rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
      omega
    have t1 : rg m' 10 - rg m' 11 = 104 - (k + 1) := by
      unfold rg; rw [(hkr 10 (by simp)).trans r10, g11,
        ipk_toNat hpre (e := iBs m D g s + b - 1) (by omega) (by omega)]
      rw [show ip m (iBs m D g s + b) = ptr m + w (104 * (iBs m D g s + b) + 0) by simp [ip],
        ipk_toNat hpre (e := iBs m D g s + b) (by omega) (by decide)]
      have : 104 * (iBs m D g s + b) = 104 * (iBs m D g s + b - 1) + 104 := by
        rw [show iBs m D g s + b = iBs m D g s + b - 1 + 1 by omega, Nat.mul_add]; omega
      omega
    rw [hBR'.1, hBR'.2, hBR.1, hBR.2, t0, t1,
      rg_of ((hkr 19 (by simp)).trans q19) (by omega), rg_of ((hkr 21 (by simp)).trans q21) (by omega),
      rg_of ((hkr 26 (by simp)).trans q26) (by omega), rg_of q19 (by omega), rg_of q21 (by omega),
      rg_of q26 (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C10553
