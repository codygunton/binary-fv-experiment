import ZesuExec.Fn.SortBlock.C9057.IpS4Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: cut facts of segment 4's element-loop cuts (S33)

The reversal and roll loops (`r1`, `r2`, `r3`, `bw`) and `mergeInternal`'s closing `blockSwap`
(`i6`) start in `SIx` at two distinct items (`ix_facts`); `mergeExternal`'s comparator return
(`e2`) starts in `SEl` at the B element, the cache element and the destination (`cutEl_facts`).
Imported by `IpCuts.lean` only (`CUT_IMPORTS`; `LvElemCuts` needs the plan).
-/

namespace ZesuExec.Fn.SortBlock.C9057.S4
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS pa pb pe neg)

section
variable {m mh : Machine}

theorem ip_addw (a b : Nat) : ip m a + w b * w 24 = ip m (a + b) := by
  simp only [ip, w, BitVec.ofNat_mul_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; omega

theorem ip_subw {a b : Nat} (h : b ≤ a) : ip m a - w b * w 24 = ip m (a - b) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  rw [Nat.add_sub_cancel, ← ip_addw c b, BitVec.add_sub_cancel]

theorem ip_addo (a o : Nat) : ip m a + w o - w o = ip m a := BitVec.add_sub_cancel _ _

theorem s4w24 (b : Nat) : w b * w 24 = w (24 * b) := by
  simp only [w, BitVec.ofNat_mul_ofNat, Nat.mul_comm]

theorem ix_back {a b : Nat} (hb : b ≤ a) (h64 : b < 2 ^ 64) :
    ip m a + BitVec.ofInt 64 0 - w (24 * (w b).toNat) = ip m (a - b) := by
  have hb' : (w b).toNat = b := by simp only [w, BitVec.toNat_ofNat]; omega
  rw [hb', show ∀ y : Word, y + BitVec.ofInt 64 0 = y from fun y => BitVec.add_zero y]
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  rw [Nat.add_sub_cancel, ← ip_addw c b, s4w24, BitVec.add_sub_cancel]

theorem xor_ones {t : Nat} (h : t < 2 ^ 64) :
    (w t ^^^ 18446744073709551615#64).toNat = 2 ^ 64 - 1 - t := by
  rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_not]
  simp only [w, BitVec.toNat_ofNat]; omega

theorem ix_fwd {y t : Nat} (h : t < 2 ^ 64) :
    ip m y + BitVec.ofInt 64 0 - w (24 * (2 ^ 64 - 1 - t)) = ip m (y + 1 + t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ip, w, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 0).toNat = 0 from rfl]
  omega

theorem ofs12 (v : Word) : v - w 12 + BitVec.ofInt 64 12 = v := by
  rw [show BitVec.ofInt 64 12 = w 12 from rfl]; exact BitVec.sub_add_cancel _ _

theorem ofs11 (v : Word) : v - w 11 + BitVec.ofInt 64 11 = v := by
  rw [show BitVec.ofInt 64 11 = w 11 from rfl]; exact BitVec.sub_add_cancel _ _

theorem s4_len_rowsAt (G : Nat → Nat → Byte) (a n : Nat) : (rowsAt cfg.E G a n).length = n := by
  simp [rowsAt]

theorem rp_fin1 {P : RPar} {lr bAe ix : Nat} (hbs : P.bs lr bAe ix + (P.n - ix) * P.K = bAe)
    (hix : ix = P.n) (hbe : bAe ≤ P.e) : P.la lr bAe ix + P.ll ix ≤ P.e := by
  subst hix; rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hbs; unfold RPar.bs at hbs; omega

theorem rp_fin2 {P : RPar} {lr bAe ix : Nat} : P.a ≤ P.la lr bAe ix := by unfold RPar.la; omega

theorem rp_fin3 {P : RPar} {ll : Nat} (h5 : 512 < ll) (h : ll ≤ P.b2e - P.b2s) : P.b2s + ll ≤ P.b2e := by
  omega

/-- The final merge's ranges: `lastA` then `B` up to `B.end ≤ len`; `buffer2` below the pair. -/
theorem s4_fin_bounds {x : Vars} {F} (hP : YFin m mh x F) (hlv : LvOk m (x 0) (x 1))
    (hj : 2 * x 2 * x 0 < x 1) :
    yla m x + yll m x ≤ ye m x ∧ ye m x ≤ len m ∧ (yP m x).a ≤ yla m x ∧
      (512 < yll m x → yb2s m x + yll m x ≤ (yP m x).b2e ∧ (yP m x).b2e ≤ (yP m x).a) := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hpo⟩, -, -, hri, hix, -⟩ := hP
  have hel : (yP m x).e ≤ len m := (C10553.pair_bounds hlv hj).2.2.1
  obtain ⟨⟨hK, -, -, -, -, hbe, hbs⟩, -, hlast, -⟩ := hri
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb2a, -⟩ := hpo
  exact ⟨rp_fin1 hbs hix hbe, hel, rp_fin2, fun h5 => ⟨rp_fin3 h5 (hlast.2 h5).2.1, hb2a⟩⟩

/-- A rolling step's blocks: `blockB = [bBs, bBe)` nonempty inside the items. -/
theorem s4_step_bounds {x : Vars} {F} (hP : YStep m mh x F) (hlv : LvOk m (x 0) (x 1))
    (hj : 2 * x 2 * x 0 < x 1) :
    x 7 < x 8 ∧ x 8 ≤ len m ∧ ybs m x ≤ x 6 ∧ x 6 = x 7 ∧ x 8 ≤ x 6 + yK m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, -, -, hri, hbb, hix, h78, -⟩ := hP
  obtain ⟨-, -, hel, -⟩ := C10553.pair_bounds hlv hj
  obtain ⟨⟨hK, -, -, -, -, hbe, hbs⟩, -⟩ := hri
  rcases hbb with ⟨h1, h2⟩ | ⟨h1, -⟩
  · refine ⟨h78, ?_, ?_, h1.symm, ?_⟩
    · have : x 8 ≤ ye m x := by rw [h2]; exact Nat.min_le_right _ _
      exact Nat.le_trans this hel
    · simp only [ybs, yP] at hbs ⊢; omega
    · rw [h2]; exact Nat.min_le_left _ _
  · omega

theorem s4r1_cut {m mh : Machine} (hA : (s4F .r1).A m mh) :
    Env.WF (S4.env .r1 m mh) S4.r1.S ∧ Match (S4.env .r1 m mh) S4.r1.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.r1.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, -, -, -, -, ht, -⟩ := hP
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨r10, r11, -, -, r14, -⟩ := hr
  have hl28 := lvLen hpre
  have e0 : mh.reg 11 + mh.reg 14 * w 24 = ip m (ybs m x + x 12) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, show (14 : Fin 32) = Fin.ofNat 32 14 from rfl,
      r11, r14, ip_addw]
  have e1 : mh.reg 10 - (mh.reg 14 + 1) * w 24 = ip m (x 7 - 1 - x 12) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (14 : Fin 32) = Fin.ofNat 32 14 from rfl,
      r10, r14, show w (x 12) + 1 = w (x 12 + 1) by simp [w, BitVec.ofNat_add_ofNat],
      ip_subw (by omega), show x 7 - (x 12 + 1) = x 7 - 1 - x 12 by omega]
  simp only [S4.env, S4.S, e0, e1]
  refine (fun H => ⟨H.1, H.2, hcom.1, hpc⟩) (ix_facts hpre hcom hs (x := ybs m x + x 12)
    (y := x 7 - 1 - x 12) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_)
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24, Sym.eval_var, Sym.eval_lit, BinOp.eval, ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, r14, r11]
    rw [ix_back (a := ybs m x + x 12) (b := x 12) (by omega) (by omega), Nat.add_sub_cancel]
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24n, Sym.eval_var, Sym.eval_lit, BinOp.eval,
      ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ, r14, r10,
      xor_ones (show x 12 < 2 ^ 64 by omega), ix_fwd (show x 12 < 2 ^ 64 by omega)]
    congr 1; omega

theorem s4r2_cut {m mh : Machine} (hA : (s4F .r2).A m mh) :
    Env.WF (S4.env .r2 m mh) S4.r2.S ∧ Match (S4.env .r2 m mh) S4.r2.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.r2.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, -, -, -, -, ht, -⟩ := hP
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨r10, -, r16, r17, -⟩ := hr
  have hl28 := lvLen hpre
  have e0 : mh.reg 10 + mh.reg 16 * w 24 = ip m (x 7 + x 12) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (16 : Fin 32) = Fin.ofNat 32 16 from rfl,
      r10, r16, ip_addw]
  have e1 : mh.reg 17 - w 12 = ip m (x 8 - 1 - x 12) := by
    rw [show (17 : Fin 32) = Fin.ofNat 32 17 from rfl, r17, ip_addo]
  simp only [S4.env, S4.S, e0, e1]
  refine (fun H => ⟨H.1, H.2, hcom.1, hpc⟩) (ix_facts hpre hcom hs (x := x 7 + x 12)
    (y := x 8 - 1 - x 12) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_)
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24, Sym.eval_var, Sym.eval_lit, BinOp.eval, ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, r16, r10]
    rw [ix_back (a := x 7 + x 12) (b := x 12) (by omega) (by omega), Nat.add_sub_cancel]
  · rw [Sym.eval_ptr]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
    rw [← e1, ofs12]; rfl

theorem s4r3_cut {m mh : Machine} (hA : (s4F .r3).A m mh) :
    Env.WF (S4.env .r3 m mh) S4.r3.S ∧ Match (S4.env .r3 m mh) S4.r3.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.r3.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, -, -, -, -, -, ht, -⟩ := hP
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨r10, r12, -, r15, -⟩ := hr
  have hl28 := lvLen hpre
  have e0 : mh.reg 10 + mh.reg 15 * w 24 = ip m (ybs m x + x 12) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (15 : Fin 32) = Fin.ofNat 32 15 from rfl,
      r10, r15, ip_addw]
  have e1 : mh.reg 12 - w 12 = ip m (x 8 - 1 - x 12) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo]
  simp only [S4.env, S4.S, e0, e1]
  refine (fun H => ⟨H.1, H.2, hcom.1, hpc⟩) (ix_facts hpre hcom hs (x := ybs m x + x 12)
    (y := x 8 - 1 - x 12) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_)
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24, Sym.eval_var, Sym.eval_lit, BinOp.eval, ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, r15, r10]
    rw [ix_back (a := ybs m x + x 12) (b := x 12) (by omega) (by omega), Nat.add_sub_cancel]
  · rw [Sym.eval_ptr]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
    rw [← e1, ofs12]; rfl

theorem s4bw_cut {m mh : Machine} (hA : (s4F .bw).A m mh) :
    Env.WF (S4.env .bw m mh) S4.bw.S ∧ Match (S4.env .bw m mh) S4.bw.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.bw.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨h78, h8l, hb6, h67, -⟩ := s4_step_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, hri, -, hix, -, -, -, hK8, ht, -⟩ := hP
  have hbK : ybs m x + yK m x ≤ x 6 := by
    obtain ⟨⟨hK, -, -, -, -, -, hbs⟩, -⟩ := hri
    have : yK m x ≤ (yn m x - x 9) * yK m x := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hix)
    simp only [ybs, yK, yn] at hbs this ⊢; omega
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨r1, r10, r11, -⟩ := hr
  have hl28 := lvLen hpre
  have e0 : mh.reg 1 + mh.reg 11 * w 24 = ip m (ybs m x + x 12) := by
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, show (11 : Fin 32) = Fin.ofNat 32 11 from rfl,
      r1, r11, ip_addw]
  have e1 : mh.reg 10 + mh.reg 11 * w 24 = ip m (x 7 + x 12) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, show (11 : Fin 32) = Fin.ofNat 32 11 from rfl,
      r10, r11, ip_addw]
  simp only [S4.env, S4.S, e0, e1]
  refine (fun H => ⟨H.1, H.2, hcom.1, hpc⟩) (ix_facts hpre hcom hs (x := ybs m x + x 12)
    (y := x 7 + x 12) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_)
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24, Sym.eval_var, Sym.eval_lit, BinOp.eval, ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, r11, r1]
    rw [ix_back (a := ybs m x + x 12) (b := x 12) (by omega) (by omega), Nat.add_sub_cancel]
  · simp only [Sym.eval_bin, Sym.eval_ptr, ix24, Sym.eval_var, Sym.eval_lit, BinOp.eval, ix24_eval]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ, r11, r10]
    rw [ix_back (a := x 7 + x 12) (b := x 12) (by omega) (by omega), Nat.add_sub_cancel]

theorem s4i6_cut {m mh : Machine} (hA : (s4F .i6).A m mh) :
    Env.WF (S4.env .i6 m mh) S4.i6.S ∧ Match (S4.env .i6 m mh) S4.i6.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.i6.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, Gm, ⟨h5, -⟩, hyf, ht, -⟩ := hP
  rw [s4_len_rowsAt] at hyf
  replace hyf : x 11 = ye m x - (yla m x + yll m x) := hyf
  obtain ⟨hb2a, hb2b⟩ := hb2 h5
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨-, -, r11, r12, -⟩ := hr
  have hl28 := lvLen hpre
  have e0 : mh.reg 11 - w 11 = ip m (yb2s m x + x 10 + x 12) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11, ip_addo]
  have e1 : mh.reg 12 - w 11 = ip m (yla m x + x 10 + x 11 + x 12) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, r12, ip_addo]
  simp only [S4.env, S4.S, e0, e1]
  refine (fun H => ⟨H.1, H.2, hcom.1, hpc⟩) (ix_facts hpre hcom hs (x := yb2s m x + x 10 + x 12)
    (y := yla m x + x 10 + x 11 + x 12) (by omega) (by omega) (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_)
  · rw [Sym.eval_ptr]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero]
    rw [← e0, ofs11]; rfl
  · rw [Sym.eval_ptr]
    simp only [envIx, entryEnv, Env.base, List.getD_cons_zero, List.getD_cons_succ]
    rw [← e1, ofs11]; rfl

theorem s4e2_cut {m mh : Machine} (hA : (s4F .e2).A m mh) :
    Env.WF (S4.env .e2 m mh) S4.e2.S ∧ Match (S4.env .e2 m mh) S4.e2.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = S4.e2.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hr⟩ := s4F_A hA
  obtain ⟨hle, hel, hal, -⟩ := s4_fin_bounds hP hlv hip.2.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hs, -, -, -, ⟨h5, -⟩, h10, h11, -⟩ := hP
  rw [s4_len_rowsAt] at h11
  replace h11 : x 11 + x 12 < ye m x - (yla m x + yll m x) := h11
  simp only [S4.regs, RegsAre] at hr
  obtain ⟨r9, -, -, r20, r21, -⟩ := hr
  have hl28 := lvLen hpre
  obtain ⟨L1, L2, L3, L4, L5⟩ := el_layout hpre
  have e9 := el_ip hpre (m := m) (e := yla m x + x 10 + x 11 + x 12) (by omega)
  have e20 := el_cp hpre (m := m) (k := x 10) (by omega)
  have e21 := el_ip hpre (m := m) (e := yla m x + yll m x + x 11 + x 12) (by omega)
  have ⟨wf, mt⟩ := cutEl_facts (r0 := 21) (r1 := 20) (rd := 9) hpre hcom (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;>
      simp only [r9, r20, r21, e9, e20, e21] <;> omega)
    (by simp only [r9, r20, r21, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true, e9, e20, e21]
        omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl)
        · rw [r21]; exact el_item_ok hpre hs (by omega)
        · rw [r20]; exact el_cache_ok hpre hcom (by omega)
        · rw [r9]; exact el_item_ok hpre hs (by omega))
  exact ⟨wf, mt, hcom.1, hpc⟩

end

end ZesuExec.Fn.SortBlock.C9057.S4
