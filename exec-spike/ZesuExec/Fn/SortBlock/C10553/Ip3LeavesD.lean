import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the drop's internal merge and the roll, leaves (S28, P3; plan 435–447)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64 Inv MergeOf Sorted)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

section
variable {m mh m' : Machine}

private theorem byteList_congr {f g : Nat → Byte} :
    ∀ (k n : Nat), (∀ j, k ≤ j → j < k + n → f j = g j) → byteList f k n = byteList g k n
  | _, 0, _ => rfl
  | k, n + 1, h => by
    simp only [byteList]
    rw [h k (Nat.le_refl _) (by omega),
      byteList_congr (k + 1) n (fun j h1 h2 => h j (by omega) (by omega))]

/-- A frame slot read across a step that keeps every frame byte. -/
theorem sN_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {o : Nat} (ho : o + 8 ≤ cfg.fs) : sN o m m' = sN o m mh := by
  unfold sN MergeInPlace.u64
  rw [byteList_congr o 8 fun j _ hj => by rw [hk j (by omega)]]

theorem bI0_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    bI0 m m' = bI0 m mh := by
  have := sN_keep hk (o := 280) (by simp [cfg_fs])
  unfold sN at this
  simp only [bI0, slS, this]

theorem rN_eq {r r' : Nat} (h : m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r')) : rN r m' = rN r' mh := by
  simp only [rN, h]

theorem rN_w {r v : Nat} (h : m'.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) : rN r m' = v := by
  simp only [rN, h, w, BitVec.toNat_ofNat]; omega

/-- The cache across a step that keeps every frame byte. -/
theorem cache_fr {Ch : Nat → Nat → Byte}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (h : CacheIs m mh Ch) : CacheIs m m' Ch :=
  h.keep fun e he o ho => by
    unfold cbase; rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

/-- The numbers inside a drop. -/
theorem drop_bounds {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (h : XDrop m mh x F) :
    xe m x ≤ len m ∧ (xP m x).b2e ≤ xa m x ∧ xa m x ≤ xla m x ∧ xla m x + xll m x ≤ xbs m x ∧
      xbs m x + xK m x ≤ xe m x ∧ 0 < xK m x ∧ (512 < xK m x → xb2s m x + xK m x ≤ (xP m x).b2e) ∧
      (512 < xll m x → xb2s m x + xll m x ≤ (xP m x).b2e) ∧ xbs m x - x 5 ≤ x 10 ∧ x 10 ≤ xbs m x ∧
      x 5 ≤ xK m x ∧ x 5 ≤ x 4 := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, ⟨hI, -, hix, -⟩, ⟨hs1, hs2, -⟩, -, -⟩ := h
  have hrb := roll_bounds hI hok
  have hpe := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨⟨hK, -, hl4, hlK, hlr, hbe, hpos⟩, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb2, -, -, h512⟩ := hok
  have hKn : (xP m x).K ≤ ((xP m x).n - x 9) * (xP m x).K := Nat.le_mul_of_pos_left _ (by omega)
  have hb2' := fun h5 => (hb2 (h512 h5)).2
  simp only [xe, xa, xla, xll, xbs, xK, xb2s, xP, RPar.bs, RPar.la, RPar.ll, RPar.Ac] at *
  refine ⟨hpe, hrb.2.2.1, hrb.1, ?_, ?_, hK, fun h5 => ?_, hrb.2.2.2, hs1, hs2, hlK, hl4⟩
  · omega
  · omega
  · have := hb2' h5; omega

theorem xchB_comm {a b : Nat} (k : Nat) (G : Nat → Nat → Byte) (h : a ≠ b) :
    xchB a b k G = xchB b a k G := by
  funext e o; simp only [xchB]
  by_cases h1 : e = a
  · subst h1; simp [h]
  · simp [h1]

theorem wd_of {r r' v : Nat} {p : Word} (h : mh.reg (Fin.ofNat 32 r) = p + w v)
    (h' : mh.reg (Fin.ofNat 32 r') = p) (hv : v < 2 ^ 64) : wd r r' mh = v := by
  simp only [wd, h, h']
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [w, BitVec.toNat_ofNat]; omega


/-- The numbers inside a roll step. -/
theorem step_bounds {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (h : XStep m mh x F) :
    xe m x ≤ len m ∧ x 7 ≤ xe m x ∧ x 7 < x 8 ∧ x 8 ≤ xe m x ∧ xbs m x ≤ x 7 := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, -, -, hI, hB, -, h78, -⟩ := h
  have hpe := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨⟨-, -, -, -, -, hbe, hpos⟩, -⟩ := hI
  refine ⟨hpe, ?_, h78, ?_, ?_⟩ <;>
    rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [xe, xbs] at * <;> omega

/-- `&items[a] + (~b)·104` is `&items[a − 1 − b]`. -/
theorem ip_xor (p : Word) {a b : Nat} (h : b + 1 ≤ a) :
    p + w (104 * a) + (w b ^^^ BitVec.ofNat 64 18446744073709551615) * w 104 = p + w (104 * (a - 1 - b)) := by
  have e : BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 := by decide
  rw [e, BitVec.xor_allOnes, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_not, w, BitVec.toNat_ofNat]
  omega

private theorem sN_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off v : Nat}
    (hm : (off, w v) ∈ L) (hv : v < 2 ^ 64) : sN off m mh = v := by
  unfold sN; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm)]
  simp only [w, BitVec.toNat_ofNat]; omega

/-- A byte loop's last byte: the two elements swapped. -/
theorem slice_fin {a b : Nat} {G : Nat → Nat → Byte}
    (hs : SliceIs cfg.E (len m) (ptr m) m' (xchB a b cfg.E G)) :
    SliceIs cfg.E (len m) (ptr m) m' (swapE G a b) :=
  hs.congr fun e _ o ho => xchB_full a b G e o ho

theorem w_shr1' {d : Nat} (hd : d < 2 ^ 64) : w d >>> ((BitVec.ofNat 64 1).toNat % 64) = w (d / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hd]; simp; omega

/-- `&items[−1] + 104·k` is `&items[k − 1]`. -/
theorem pm_ip (m : Machine) {k : Nat} (hk : 1 ≤ k) (hk2 : k < 2 ^ 26) :
    pm m + w k * w 104 = ip m (k - 1) := by
  unfold pm ip; rw [w_mul, BitVec.add_assoc, w_add]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [w, BitVec.toNat_ofNat]; omega
end

theorem B10553.leaf_8007baf4_0 : LeafGoal B10553.plan B10553.plan.cuts[435]! (B10553.plan.leaves 0x8007baf4)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hst := stepF_net hpre hcom hm hso ⟨rfl, by decide, rfl, rfl⟩
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => frame_keep_hi hm (by decide) (by decide) hcom hpre (Nat.zero_le j) hj
  have hsl' := slotsAre_keep hm (by decide) (by rfl) hsl
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 13) := ZesuExec.Fn.Rotate.reg_at hm 11
  have k12 : m'.reg (Fin.ofNat 32 12) = w 0 := ZesuExec.Fn.Rotate.reg_at hm 12
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 20) + mh.reg (Fin.ofNat 32 13) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 13
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 10) := ZesuExec.Fn.Rotate.reg_at hm 14
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r13, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G4, hM, rfl, hK, h12⟩ := hP
      exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG.keep hst.2,
        hC.keep (cache_keep hm (by decide) (by decide) hcom hpre (Nat.le_refl _)), hdp, hspl, hmin,
        G4, hM, (xchB_zero _ _ _).symm, hK, h12, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, k11.trans r13, k12, ?_,
        k14.trans (by rw [r10]; exact (BitVec.add_zero _).symm), (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xbs m x + x 12)
      rw [k13, r20, r13, r27, w_mul, ip, ip, add_w_add]
      congr 2; omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq k11, rN_w k12 (by decide)]
    omega


theorem B10553.leaf_8007bb08_0 : LeafGoal B10553.plan B10553.plan.cuts[436]! (B10553.plan.leaves 0x8007bb08)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G4, hM, rfl, hK, h12, h13⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 ≠ mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r12, r27, show (1 : Word) = w 1 from rfl, w_add, h])
  have h13' : x 13 < 104 := h13
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 12 mh = x 13 from rN_w r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := xb2s m x + x 12) hpre hcom (by omega) (by omega)
    (by omega) h13 hG (by simp only [bkAddr]; rw [r13, r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r14, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k12 : m'.reg (Fin.ofNat 32 12) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 12) + 1 = _
    rw [r12, show (1 : Word) = w 1 from rfl, w_add]
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 13) :=
    (ZesuExec.Fn.Rotate.reg_at hm 13).trans (bkReg_eval mh _ 0 13 (some 12) rfl)
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 14) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]
    show (Sym.ptr 1 1).eval (envBK cfg 13 (some 12) 14 none m mh) = _
    rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hst.2.1, cache_fr hk hC, hdp, hspl, hmin,
        G4, hM, rfl, hK, h12, show x 13 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11, k12,
        k13.trans r13, ?_, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xb2s m x + x 12) + w (x 13 + 1)
      rw [k14, r14, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)), rN_w k12 (by omega),
      show rN 12 mh = x 13 from rN_w r12 (by omega)]
    omega

theorem B10553.leaf_8007bb60_0 : LeafGoal B10553.plan B10553.plan.cuts[438]! (B10553.plan.leaves 0x8007bb60)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r22, r23, r25, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G5, hCp, rfl, h12, h13⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 13) + 1 ≠ mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r13, r27, show (1 : Word) = w 1 from rfl, w_add, h])
  have h13' : x 13 < 104 := h13
  have hQ : xbs m x + xK m x - (xbs m x - x 10) = x 10 + xK m x := by omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 13 from rN_w r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xbs m x + xK m x - (xbs m x - x 10) + x 12 ≠ x 10 + x 12 := by omega
  rw [xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xbs m x + xK m x - (xbs m x - x 10) + x 12) (b := x 10 + x 12) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 12, 18, 19, 22, 23, 25, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k13 : m'.reg (Fin.ofNat 32 13) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]
    show mh.reg (Fin.ofNat 32 13) + 1 = _
    rw [r13, show (1 : Word) = w 1 from rfl, w_add]
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 14) :=
    (ZesuExec.Fn.Rotate.reg_at hm 14).trans (bkReg_eval mh _ 0 14 (some 13) rfl)
  have k15 : m'.reg (Fin.ofNat 32 15) = mh.reg (Fin.ofNat 32 15) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]
    show (Sym.ptr 1 1).eval (envBK cfg 14 (some 13) 15 none m mh) = _
    rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, xchB_comm (x 13 + 1) _ hab ▸ hst.2.1, cache_fr hk hC, hdp, hspl,
        hmin, G5, hCp, rfl, h12, show x 13 + 1 < 104 by omega⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, k13, k14.trans r14, ?_, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23,
        (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (x 10 + x 12) + w (x 13 + 1)
      rw [k15, r15, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 10 (by simp)), rN_w k13 (by omega),
      show rN 13 mh = x 13 from rN_w r13 (by omega)]
    omega


theorem B10553.leaf_8007be64_0 : LeafGoal B10553.plan B10553.plan.cuts[445]! (B10553.plan.leaves 0x8007be64)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r20, r21, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, hll, Gm, hMA, hMI, hx13, hx14, rfl, h15⟩ := hP
  have hYl := hMA.2.2.1
  have hai := hMA.2.1
  rw [length_rowsAt] at hx13
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 ≠ mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have h15' : x 15 < 104 := h15
  have hx15 : x 15 + 1 ≠ 104 := fun h => c1 (by
    rw [r17, r15, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have w16 : wd 16 13 mh = x 15 := wd_of r16 r13 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [w16]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xla m x + x 12 + x 13 + x 14) (b := xb2s m x + x 12 + x 14) hpre hcom
    (by omega) (by omega) (by omega) h15 hG (by simp only [bkAddr]; rw [r17, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r16, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 16) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]
    show (Sym.ptr 1 1).eval (envBK cfg 17 none 16 none m mh) = _
    rfl
  have k17 : m'.reg (Fin.ofNat 32 17) = mh.reg (Fin.ofNat 32 17) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]
    show (Sym.ptr 0 1).eval (envBK cfg 17 none 16 none m mh) = _
    rfl
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (xb2s m x + x 12 + x 14) + w (x 15 + 1) := by
    rw [k16, r16, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 15 then x 15 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hst.2.1, cache_fr hk hC, hdp, hspl, hmin, hll, Gm, hMA, hMI,
        ?_, hx14, rfl, show x 15 + 1 < 104 by omega⟩
      show x 13 = _; rw [length_rowsAt]; exact hx13
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, (kk 14 (by simp)).trans r14,
        (kk 15 (by simp)).trans r15, g16, ?_, (kk 18 (by simp)).trans r18,
        (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21, (kk 23 (by simp)).trans r23,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26,
        (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xla m x + x 12 + x 13 + x 14) + w (x 15 + 1)
      rw [k17, r17, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 24 (by simp)), rN_eq (kk 11 (by simp)), rN_eq (kk 10 (by simp)), w16,
      wd_of g16 ((kk 13 (by simp)).trans r13) (by omega)]
    omega

theorem B10553.leaf_8007bf10_0 : LeafGoal B10553.plan B10553.plan.cuts[447]! (B10553.plan.leaves 0x8007bf10)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hsb := step_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r22, r24, r25, r27, r29, r30, r31, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5, hCh, h87, h12, h13, rfl⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 15) + 1 ≠ mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r15, r27, show (1 : Word) = w 1 from rfl, w_add, h])
  have h13' : x 13 < 104 := h13
  have h12' : 2 * x 12 + 2 ≤ x 7 - xbs m x := by omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 15 mh = x 13 from rN_w r15 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 (some 15) m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 7 - 1 - x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r16, r15, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r17, r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 27, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k15 : m'.reg (Fin.ofNat 32 15) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 15]
    show mh.reg (Fin.ofNat 32 15) + 1 = _
    rw [r15, show (1 : Word) = w 1 from rfl, w_add]
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 16) :=
    (ZesuExec.Fn.Rotate.reg_at hm 16).trans (bkReg_eval mh _ 0 16 (some 15) rfl)
  have k17 : m'.reg (Fin.ofNat 32 17) = mh.reg (Fin.ofNat 32 17) :=
    (ZesuExec.Fn.Rotate.reg_at hm 17).trans (bkReg_eval mh _ 1 17 (some 15) rfl)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hst.2.1, cache_fr hk hC, hI, hB, hix, h78, h5, hCh, h87, h12,
        show x 13 + 1 < 104 by omega, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, (kk 14 (by simp)).trans r14, k15,
        k16.trans r16, k17.trans r17, (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19,
        (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29,
        (kk 30 (by simp)).trans r30, (kk 31 (by simp)).trans r31, trivial⟩
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)), rN_eq (kk 12 (by simp)),
      rN_eq (kk 13 (by simp)), rN_eq (kk 14 (by simp)), rN_w k15 (by omega),
      show rN 15 mh = x 13 from rN_w r15 (by omega)]
    omega

theorem B10553.leaf_8007bcac_0 : LeafGoal B10553.plan B10553.plan.cuts[442]! (B10553.plan.leaves 0x8007bcac)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, hll, Gm, hMA, hMI, hx12, hYl, hlt, rfl, h15⟩ := hP
  rw [length_rowsAt] at hYl
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 ≠ mh.reg (Fin.ofNat 32 10) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have h15' : x 15 < 104 := h15
  have hx15 : x 15 + 1 ≠ 104 := fun h => c1 (by
    rw [r12, r10, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have w12 : wd 12 21 mh = x 15 := wd_of r12 r21 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [w12]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 12 none 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xla m x + xll m x + x 13 + x 14 ≠ xla m x + x 12 + x 13 + x 14 := by omega
  rw [xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xla m x + xll m x + x 13 + x 14) (b := xla m x + x 12 + x 13 + x 14) hpre hcom
    (by omega) (by omega) hab h15 hG (by simp only [bkAddr]; rw [r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [9, 10, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 11) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.ptr 1 1).eval (envBK cfg 12 none 11 none m mh) = _
    rfl
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 12) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show (Sym.ptr 0 1).eval (envBK cfg 12 none 11 none m mh) = _
    rfl
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x + xll m x + x 13 + x 14) + w (x 15 + 1) := by
    rw [k12, r12, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 15 then x 15 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, xchB_comm (x 15 + 1) _ hab ▸ hst.2.1, cache_fr hk hC, hdp, hspl,
        hmin, hll, Gm, hMA, hMI, hx12, ?_, hlt, rfl, show x 15 + 1 < 104 by omega⟩
      show _ < (rowsAt _ _ _ _).length; rw [length_rowsAt]; exact hYl
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, ?_, g12, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, trivial⟩
      show _ = ip m (xla m x + x 12 + x 13 + x 14) + w (x 15 + 1)
      rw [k11, r11, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 24 (by simp)), rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), w12,
      wd_of g12 ((kk 21 (by simp)).trans r21) (by omega)]
    omega

theorem B10553.leaf_8007bd28_0 : LeafGoal B10553.plan B10553.plan.cuts[443]! (B10553.plan.leaves 0x8007bd28)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r9, r10, r13, r14, r18, r19, r20, r22, r23, r24, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, hll, Gm, hMA, hMI, hx12, hYl, hlt, rfl, h15⟩ := hP
  rw [length_rowsAt] at hYl
  have hb2 := hdb.2.2.2.2.2.2.2.1 hll
  have c1 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 14) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have h15' : x 15 < 104 := h15
  have hx15 : x 15 + 1 ≠ 104 := fun h => c1 (by
    rw [r10, r14, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add, h, ip, ip, add_w_add]
    congr 2)
  have w10 : wd 10 13 mh = x 15 := wd_of r10 r13 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [w10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 10 none 26 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xb2s m x + x 12 ≠ xla m x + x 12 + x 13 := by omega
  rw [xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xb2s m x + x 12) (b := xla m x + x 12 + x 13) hpre hcom
    (by omega) (by omega) hab h15 hG (by simp only [bkAddr]; rw [r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r26, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [5, 9, 13, 14, 18, 19, 20, 22, 23, 24, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.ptr 0 1).eval (envBK cfg 10 none 26 none m mh) = _
    rfl
  have k26 : m'.reg (Fin.ofNat 32 26) = mh.reg (Fin.ofNat 32 26) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 26]
    show (Sym.ptr 1 1).eval (envBK cfg 10 none 26 none m mh) = _
    rfl
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xb2s m x + x 12) + w (x 15 + 1) := by
    rw [k10, r10, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 15 then x 15 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, xchB_comm (x 15 + 1) _ hab ▸ hst.2.1, cache_fr hk hC, hdp, hspl,
        hmin, hll, Gm, hMA, hMI, hx12, ?_, hlt, rfl, show x 15 + 1 < 104 by omega⟩
      show _ < (rowsAt _ _ _ _).length; rw [length_rowsAt]; exact hYl
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 5 (by simp)).trans r5, (kk 9 (by simp)).trans r9, g10, (kk 13 (by simp)).trans r13,
        (kk 14 (by simp)).trans r14, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        ?_, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xla m x + x 12 + x 13) + w (x 15 + 1)
      rw [k26, r26, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 24 (by simp)), rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), w10,
      wd_of g10 ((kk 13 (by simp)).trans r13) (by omega)]
    omega


theorem B10553.leaf_8007bb50_0 : LeafGoal B10553.plan B10553.plan.cuts[437]! (B10553.plan.leaves 0x8007bb50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hst := stepF_net hpre hcom hm hso ⟨rfl, by decide, rfl, rfl⟩
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => frame_keep_hi hm (by decide) (by decide) hcom hpre (Nat.zero_le j) hj
  have hsl' := slotsAre_keep hm (by decide) (by rfl) hsl
  have k13 : m'.reg (Fin.ofNat 32 13) = w 0 := ZesuExec.Fn.Rotate.reg_at hm 13
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 12) + mh.reg (Fin.ofNat 32 10) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 14
  have k15 : m'.reg (Fin.ofNat 32 15) = mh.reg (Fin.ofNat 32 11) := ZesuExec.Fn.Rotate.reg_at hm 15
  have kk : ∀ r ∈ [9, 10, 11, 12, 18, 19, 22, 23, 25, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r18, r19, r22, r23, r25, r27, r29, -⟩ := hr'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G5, hCp, rfl, h12⟩ := hP
      exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG.keep hst.2,
        hC.keep (cache_keep hm (by decide) (by decide) hcom hpre (Nat.le_refl _)), hdp, hspl, hmin,
        G5, hCp, (xchB_zero _ _ _).symm, h12, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, k13, ?_, k15.trans (by rw [r11]; exact (BitVec.add_zero _).symm),
        (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19, (kk 22 (by simp)).trans r22,
        (kk 23 (by simp)).trans r23, (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xbs m x + xK m x - (xbs m x - x 10) + x 12)
      rw [k14, r12, r10, r27, w_mul, ip, ip, add_w_add]
      congr 2; omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 10 (by simp)), rN_w k13 (by decide)]
    omega

theorem B10553.leaf_8007be50_0 : LeafGoal B10553.plan B10553.plan.cuts[444]! (B10553.plan.leaves 0x8007be50)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hst := stepF_net hpre hcom hm hso ⟨rfl, by decide, rfl, rfl⟩
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => frame_keep_hi hm (by decide) (by decide) hcom hpre (Nat.zero_le j) hj
  have hsl' := slotsAre_keep hm (by decide) (by rfl) hsl
  have k15 : m'.reg (Fin.ofNat 32 15) = mh.reg (Fin.ofNat 32 9) +
      (mh.reg (Fin.ofNat 32 14) + mh.reg (Fin.ofNat 32 10) * mh.reg (Fin.ofNat 32 27)) :=
    ZesuExec.Fn.Rotate.reg_at hm 15
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 13) := ZesuExec.Fn.Rotate.reg_at hm 16
  have k17 : m'.reg (Fin.ofNat 32 17) = mh.reg (Fin.ofNat 32 12) := ZesuExec.Fn.Rotate.reg_at hm 17
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 20, 21, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r18, r20, r21, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 15 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, hll, Gm, hMA, hMI, hx13, hx14, rfl⟩ := hP
      exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG.keep hst.2,
        hC.keep (cache_keep hm (by decide) (by decide) hcom hpre (Nat.le_refl _)), hdp, hspl, hmin,
        hll, Gm, hMA, hMI, hx13, hx14, (xchB_zero _ _ _).symm, show 0 < 104 by decide⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, (kk 14 (by simp)).trans r14, ?_,
        k16.trans (by rw [r13]; exact (BitVec.add_zero _).symm),
        k17.trans (by rw [r12]; exact (BitVec.add_zero _).symm),
        (kk 18 (by simp)).trans r18, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xla m x + x 12 + x 13 + x 14 + 1)
      rw [k15, r9, r14, r10, r27, w_mul, w_add, add_w_add, ip]
      congr 2; omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 24 (by simp)), rN_eq (kk 11 (by simp)), rN_eq (kk 10 (by simp)),
      wd_of (r := 16) (r' := 13) (v := 0) (p := mh.reg (Fin.ofNat 32 13))
        (k16.trans (BitVec.add_zero _).symm) (kk 13 (by simp)) (by decide)]
    omega

theorem B10553.leaf_8007bef8_0 : LeafGoal B10553.plan B10553.plan.cuts[446]! (B10553.plan.leaves 0x8007bef8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hsb := step_bounds hlv hip hP
  have hl := len_lt hpre
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hst := stepF_net hpre hcom hm hso ⟨rfl, by decide, rfl, rfl⟩
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => frame_keep_hi hm (by decide) (by decide) hcom hpre (Nat.zero_le j) hj
  have hsl' := slotsAre_keep hm (by decide) (by rfl) hsl
  have k15 : m'.reg (Fin.ofNat 32 15) = w 0 := ZesuExec.Fn.Rotate.reg_at hm 15
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 10) + mh.reg (Fin.ofNat 32 14) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 16
  have k17 : m'.reg (Fin.ofNat 32 17) = mh.reg (Fin.ofNat 32 20) +
      (mh.reg (Fin.ofNat 32 14) ^^^ BitVec.ofNat 64 18446744073709551615) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 17
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 24, 25, 27, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r18, r19, r20, r22, r24, r25, r27, r29, r30, r31, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5, hCh, h87, h12, rfl⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG.keep hst.2,
        hC.keep (cache_keep hm (by decide) (by decide) hcom hpre (Nat.le_refl _)), hI, hB, hix, h78, h5, hCh,
        h87, h12, show 0 < 104 by decide, (xchB_zero _ _ _).symm⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, (kk 14 (by simp)).trans r14, k15, ?_, ?_,
        (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20,
        (kk 22 (by simp)).trans r22, (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25,
        (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, (kk 30 (by simp)).trans r30,
        (kk 31 (by simp)).trans r31, trivial⟩
      · show _ = ip m (xbs m x + x 12)
        rw [k16, r10, r14, r27, w_mul, ip, ip, add_w_add]
        congr 2; omega
      · show _ = ip m (x 7 - 1 - x 12)
        rw [k17, r20, r14, r27, ip, ip, ip_xor _ (by omega)]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)), rN_eq (kk 12 (by simp)),
      rN_eq (kk 13 (by simp)), rN_eq (kk 14 (by simp)), rN_w k15 (by decide)]
    omega

theorem B10553.leaf_8007bb08_1 : LeafGoal B10553.plan B10553.plan.cuts[436]! (B10553.plan.leaves 0x8007bb08)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G4, hM, rfl, hK, h12, h13⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 11) ≠ mh.reg (Fin.ofNat 32 21) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have h13' : x 13 < 104 := h13
  have hl := len_lt hpre
  have hx13 : x 13 = 103 := by
    rw [r12, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hx12 : x 12 + 1 < xK m x := by
    have : x 12 ≠ xK m x - 1 := fun h => c2 (by rw [r11, r21, h])
    omega
  have s296 : sN 296 m mh = xK m x := sN_of hsl (by simp [ipSlots]) (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 12 mh = x 13 from rN_w r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := xb2s m x + x 12) hpre hcom (by omega) (by omega)
    (by omega) h13 hG (by simp only [bkAddr]; rw [r13, r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r14, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m' (bswapG G4 (xbs m x) (xb2s m x) (x 12 + 1)) := by
    rw [← bswapG_succ G4 (by omega) (.inr (.inl (by omega)))]
    rw [hx13] at hst
    exact slice_fin hst.2.1
  have kk : ∀ r ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 10
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 11) + 1 := ZesuExec.Fn.Rotate.reg_at hm 13
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 12 + 1) := by
    rw [k13, r11, show (1 : Word) = w 1 from rfl, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hdp, hspl, hmin, G4, hM, rfl, hK, hx12⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, ?_, g13, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21,
        (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (xb2s m x + (x 12 + 1))
      rw [k10, r10, ip, ip, show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
      congr 2 <;> omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]), s296,
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_w g13 (by omega),
      show rN 11 mh = x 12 from rN_w r11 (by omega), show rN 12 mh = x 13 from rN_w r12 (by omega)]
    omega

theorem B10553.leaf_8007bb60_1 : LeafGoal B10553.plan B10553.plan.cuts[438]! (B10553.plan.leaves 0x8007bb60)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r18, r19, r22, r23, r25, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G5, hCp, rfl, h12, h13⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 13) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 22) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have h13' : x 13 < 104 := h13
  have hl := len_lt hpre
  have hx13 : x 13 = 103 := by
    rw [r13, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hx12 : x 12 + 1 < xbs m x - x 10 := by
    have : x 12 + 1 ≠ xbs m x - x 10 := fun h => c2 (by
      rw [r10, r22, show (1 : Word) = w 1 from rfl, w_add, h])
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 13 mh = x 13 from rN_w r13 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 14 (some 13) 15 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hab : xbs m x + xK m x - (xbs m x - x 10) + x 12 ≠ x 10 + x 12 := by omega
  rw [xchB_comm _ _ (Ne.symm hab)] at hG
  have hst := stepBK (a := xbs m x + xK m x - (xbs m x - x 10) + x 12) (b := x 10 + x 12) hpre hcom
    (by omega) (by omega) hab h13 hG (by simp only [bkAddr]; rw [r14, r13, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (x 12 + 1)) := by
    rw [← bswapG_succ G5 (by omega) (.inl (by omega))]
    have := hst.2.1
    rw [hx13, xchB_comm _ _ hab] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 12, 18, 19, 22, 23, 25, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + 1 := ZesuExec.Fn.Rotate.reg_at hm 10
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 11) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 11
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by
    rw [k10, r10, show (1 : Word) = w 1 from rfl, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hdp, hspl, hmin, G5, hCp, rfl, hx12⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, g10, ?_, (kk 12 (by simp)).trans r12, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23,
        (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      show _ = ip m (x 10 + (x 12 + 1))
      rw [k11, r11, ip, ip, show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
      congr 2 <;> omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_w g10 (by omega),
      show rN 10 mh = x 12 from rN_w r10 (by omega), show rN 13 mh = x 13 from rN_w r13 (by omega),
      show rN 22 mh = xbs m x - x 10 from rN_w r22 (by omega)]
    omega

theorem B10553.leaf_8007be64_1 : LeafGoal B10553.plan B10553.plan.cuts[445]! (B10553.plan.leaves 0x8007be64)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r20, r21, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, hll, Gm, hMA, hMI, hx13, hx14, rfl, h15⟩ := hP
  have hYl := hMA.2.2.1
  have hai := hMA.2.1
  have hb2 := hdb.2.2.2.2.2.2.2.1 hll
  rw [length_rowsAt] at hx13
  have hl := len_lt hpre
  have c1 : mh.reg (Fin.ofNat 32 17) + 1 = mh.reg (Fin.ofNat 32 15) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, Env.base, bkAddr] using this
  have c2 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 11) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have h15' : x 15 < 104 := h15
  have hx15 : x 15 = 103 := by
    rw [r17, r15, ip, ip] at c1
    have hA : 104 * (xla m x + x 12 + x 13 + x 14 + 1) < 2 ^ 62 := by omega
    bv_omega
  have hx14 : x 14 + 1 < xll m x - x 12 := by
    have : x 14 + 1 ≠ xll m x - x 12 := fun h => c2 (by
      rw [r10, r11, show (1 : Word) = w 1 from rfl, w_add, h])
    omega
  have w16 : wd 16 13 mh = x 15 := wd_of r16 r13 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [w16]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 17 none 16 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xla m x + x 12 + x 13 + x 14) (b := xb2s m x + x 12 + x 14) hpre hcom
    (by omega) (by omega) (by omega) h15 hG (by simp only [bkAddr]; rw [r17, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r16, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (bswapG Gm (xla m x + x 12 + x 13) (xb2s m x + x 12) (x 14 + 1)) := by
    rw [← bswapG_succ Gm (n := xll m x - x 12) (by omega) (.inr (.inl (by omega)))]
    have := hst.2.1
    rw [hx15] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 11, 14, 18, 20, 21, 23, 24, 25, 26, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = mh.reg (Fin.ofNat 32 10) + 1 := ZesuExec.Fn.Rotate.reg_at hm 10
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 12
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 13) + BitVec.ofNat 64 104 :=
    ZesuExec.Fn.Rotate.reg_at hm 13
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 14 + 1) := by
    rw [k10, r10, show (1 : Word) = w 1 from rfl, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 14 then x 14 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · refine ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hdp, hspl, hmin, hll, Gm, hMA, hMI,
        ?_, hx14, rfl⟩
      show x 13 = _; rw [length_rowsAt]; exact hx13
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, g10, (kk 11 (by simp)).trans r11, ?_, ?_,
        (kk 14 (by simp)).trans r14, (kk 18 (by simp)).trans r18,
        (kk 20 (by simp)).trans r20, (kk 21 (by simp)).trans r21, (kk 23 (by simp)).trans r23,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26,
        (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      · show _ = ip m (xla m x + x 12 + x 13 + (x 14 + 1))
        rw [k12, r12, ip, ip, show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
        congr 2 <;> omega
      · show _ = ip m (xb2s m x + x 12 + (x 14 + 1))
        rw [k13, r13, ip, ip, show BitVec.ofNat 64 104 = w 104 from rfl, add_w_add]
        congr 2 <;> omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 24 (by simp)), rN_eq (kk 11 (by simp)), rN_w g10 (by omega), w16,
      show rN 10 mh = x 14 from rN_w r10 (by omega), show rN 11 mh = xll m x - x 12 from rN_w r11 (by omega)]
    omega

theorem B10553.leaf_8007bf10_1 : LeafGoal B10553.plan B10553.plan.cuts[447]! (B10553.plan.leaves 0x8007bf10)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hsb := step_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r22, r24, r25, r27, r29, r30, r31, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5, hCh, h87, h12, h13, rfl⟩ := hP
  have hl := len_lt hpre
  have c1 : mh.reg (Fin.ofNat 32 15) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 14) + 1 ≠ mh.reg (Fin.ofNat 32 13) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have h13' : x 13 < 104 := h13
  have hx13 : x 13 = 103 := by
    rw [r15, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have h12' : 2 * x 12 + 2 ≤ x 7 - xbs m x := by omega
  have hx12 : x 12 + 1 < (x 7 - xbs m x) / 2 := by
    have : x 12 + 1 ≠ (x 7 - xbs m x) / 2 := fun h => c2 (by
      rw [r14, r13, show (1 : Word) = w 1 from rfl, w_add, h])
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 15 mh = x 13 from rN_w r15 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 (some 15) m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 7 - 1 - x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r16, r15, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r17, r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m' (revG Gr (xbs m x) (x 7 - xbs m x) (x 12 + 1)) := by
    rw [← revG_succ Gr (by omega)]
    have e : xbs m x + (x 7 - xbs m x) - 1 - x 12 = x 7 - 1 - x 12 := by omega
    rw [e]
    have := hst.2.1
    rw [hx13] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 10, 11, 12, 13, 18, 19, 20, 22, 24, 25, 27, 29, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k14 : m'.reg (Fin.ofNat 32 14) = mh.reg (Fin.ofNat 32 14) + 1 := ZesuExec.Fn.Rotate.reg_at hm 14
  have g14 : m'.reg (Fin.ofNat 32 14) = w (x 12 + 1) := by
    rw [k14, r14, show (1 : Word) = w 1 from rfl, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then x 12 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hI, hB, hix, h78, h5, hCh, h87, hx12, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        (kk 12 (by simp)).trans r12, (kk 13 (by simp)).trans r13, g14, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27,
        (kk 29 (by simp)).trans r29, (kk 30 (by simp)).trans r30, (kk 31 (by simp)).trans r31, trivial⟩
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)), rN_eq (kk 12 (by simp)),
      rN_eq (kk 13 (by simp)), rN_w g14 (by omega), show rN 14 mh = x 12 from rN_w r14 (by omega),
      show rN 15 mh = x 13 from rN_w r15 (by omega), show rN 13 mh = (x 7 - xbs m x) / 2 from rN_w r13 (by omega),
      hx13]
    omega

theorem B10553.leaf_8007bb08_3 : LeafGoal B10553.plan B10553.plan.cuts[436]! (B10553.plan.leaves 0x8007bb08)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hdb := drop_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r29, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, G4, hM, rfl, hK, h12, h13⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 12) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 21) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c3 : mh.reg (Fin.ofNat 32 26) ≠ mh.reg (Fin.ofNat 32 24) := by
    have := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have h13' : x 13 < 104 := h13
  have hl := len_lt hpre
  have hx13 : x 13 = 103 := by
    rw [r12, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hx12 : x 12 + 1 = xK m x := by
    rw [r11, r21] at c2
    have := congrArg BitVec.toNat c2
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hx10 : x 10 < xbs m x := by
    have : x 10 ≠ xbs m x := fun h => c3 (by rw [r26, r24, h])
    omega
  have s296 : sN 296 m mh = xK m x := sN_of hsl (by simp [ipSlots]) (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 12 mh = x 13 from rN_w r12 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 13 (some 12) 14 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := xb2s m x + x 12) hpre hcom (by omega) (by omega)
    (by omega) h13 hG (by simp only [bkAddr]; rw [r13, r12, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r14, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m' (bswapG G4 (xbs m x) (xb2s m x) (xK m x)) := by
    rw [← hx12, ← bswapG_succ G4 (by omega) (.inr (.inl (by omega)))]
    have := hst.2.1
    rw [hx13] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 18, 19, 22, 23, 25, 27, 29],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = w 0 := ZesuExec.Fn.Rotate.reg_at hm 10
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 9) + mh.reg (Fin.ofNat 32 24) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 11
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 9) +
      (mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22)) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, (bswapG_zero _ _ _).symm ▸ hG', cache_fr hk hC, hdp, hspl, hmin,
        _, ⟨G4, hM, .inr ⟨hK, rfl⟩⟩, rfl, show 0 < xbs m x - x 10 by omega⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, k10, ?_, ?_, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 22 (by simp)).trans r22, (kk 23 (by simp)).trans r23,
        (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27, (kk 29 (by simp)).trans r29, trivial⟩
      · show _ = ip m (x 10 + 0)
        rw [k11, r9, r24, r27, w_mul, add_w_add, ip]
        congr 2; omega
      · show _ = ip m (xbs m x + xK m x - (xbs m x - x 10))
        rw [k12, r9, r29, r22, w_sub (by omega) (by omega), r27, w_mul, add_w_add, ip]
        congr 2 <;> omega
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]), s296,
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_w k10 (by omega),
      show rN 11 mh = x 12 from rN_w r11 (by omega), show rN 12 mh = x 13 from rN_w r12 (by omega),
      show rN 22 mh = xbs m x - x 10 from rN_w r22 (by omega)]
    omega

theorem B10553.leaf_8007bf10_2 : LeafGoal B10553.plan B10553.plan.cuts[447]! (B10553.plan.leaves 0x8007bf10)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hsb := step_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r22, r24, r25, r27, r29, r30, r31, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5, hCh, h87, h12, h13, rfl⟩ := hP
  have hl := len_lt hpre
  have c1 : mh.reg (Fin.ofNat 32 15) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 14) + 1 = mh.reg (Fin.ofNat 32 13) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c3 : (mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22) - mh.reg (Fin.ofNat 32 12)) >>>
      ((BitVec.ofNat 64 1).toNat % 64) = BitVec.ofNat 64 0 := by
    have := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, beq_iff_eq] using this
  have h13' : x 13 < 104 := h13
  have hx13 : x 13 = 103 := by
    rw [r15, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have h12' : 2 * x 12 + 2 ≤ x 7 - xbs m x := by omega
  have hx12 : x 12 + 1 = (x 7 - xbs m x) / 2 := by
    rw [r14, r13, show (1 : Word) = w 1 from rfl, w_add] at c2
    have := congrArg BitVec.toNat c2
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hd : w (x 8) - w (xbs m x) - w (x 7 - xbs m x) = w (x 8 - x 7) := by
    rw [w_sub (by omega) (by omega), w_sub (by omega) (by omega)]; congr 1; omega
  have hx87 : (x 8 - x 7) / 2 = 0 := by
    rw [r29, r22, r12, hd, w_shr1' (by omega)] at c3
    have := congrArg BitVec.toNat c3
    simp only [w, BitVec.toNat_ofNat] at this; omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 15 mh = x 13 from rN_w r15 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 (some 15) m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 7 - 1 - x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r16, r15, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r17, r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)) := by
    rw [hx87, revG_zero, ← hx12, ← revG_succ Gr (by omega)]
    have e : xbs m x + (x 7 - xbs m x) - 1 - x 12 = x 7 - 1 - x 12 := by omega
    rw [e]
    have := hst.2.1
    rw [hx13] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 10, 11, 18, 19, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 29) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 12
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22) :=
    ZesuExec.Fn.Rotate.reg_at hm 13
  have g12 : m'.reg (Fin.ofNat 32 12) = w (104 * x 8) := by
    rw [k12, r29, r27, w_mul, Nat.mul_comm]
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := by
    rw [k13, r29, r22, w_sub (by omega) (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hI, hB, hix, h78, h5, hCh, h87, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        g12, g13, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 22 (by simp)).trans r22,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27,
        (kk 30 (by simp)).trans r30, (kk 31 (by simp)).trans r31, trivial⟩
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)),
      rN_w g13 (by omega), show rN 14 mh = x 12 from rN_w r14 (by omega),
      show rN 15 mh = x 13 from rN_w r15 (by omega), show rN 13 mh = (x 7 - xbs m x) / 2 from rN_w r13 (by omega),
      show rN 12 mh = x 7 - xbs m x from rN_w r12 (by omega),
      show rN 11 mh = x 8 - x 7 from rN_w r11 (by omega), hx13]
    omega

theorem B10553.leaf_8007bf10_3 : LeafGoal B10553.plan B10553.plan.cuts[447]! (B10553.plan.leaves 0x8007bf10)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hsb := step_bounds hlv hip hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r22, r24, r25, r27, r29, r30, r31, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hI, hB, hix, h78, h5, hCh, h87, h12, h13, rfl⟩ := hP
  have hl := len_lt hpre
  have c1 : mh.reg (Fin.ofNat 32 15) + 1 = mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c2 : mh.reg (Fin.ofNat 32 14) + 1 = mh.reg (Fin.ofNat 32 13) := by
    have := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have c3 : (mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22) - mh.reg (Fin.ofNat 32 12)) >>>
      ((BitVec.ofNat 64 1).toNat % 64) ≠ BitVec.ofNat 64 0 := by
    have := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa only [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv, bne_iff_ne, ne_eq] using this
  have h13' : x 13 < 104 := h13
  have hx13 : x 13 = 103 := by
    rw [r15, r27, show (1 : Word) = w 1 from rfl, w_add] at c1
    have := congrArg BitVec.toNat c1
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have h12' : 2 * x 12 + 2 ≤ x 7 - xbs m x := by omega
  have hx12 : x 12 + 1 = (x 7 - xbs m x) / 2 := by
    rw [r14, r13, show (1 : Word) = w 1 from rfl, w_add] at c2
    have := congrArg BitVec.toNat c2
    simp only [w, BitVec.toNat_ofNat] at this; omega
  have hd : w (x 8) - w (xbs m x) - w (x 7 - xbs m x) = w (x 8 - x 7) := by
    rw [w_sub (by omega) (by omega), w_sub (by omega) (by omega)]; congr 1; omega
  have hx87 : 0 < (x 8 - x 7) / 2 := by
    rw [r29, r22, r12, hd, w_shr1' (by omega)] at c3
    have : (x 8 - x 7) / 2 ≠ 0 := fun h => c3 (by rw [h])
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [show rN 15 mh = x 13 from rN_w r15 (by omega)]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 16 (some 15) 17 (some 15) m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x + x 12) (b := x 7 - 1 - x 12) hpre hcom
    (by omega) (by omega) (by omega) h13 hG (by simp only [bkAddr]; rw [r16, r15, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r17, r15, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have hG' : SliceIs cfg.E (len m) (ptr m) m'
      (revG (revG Gr (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) 0) := by
    rw [revG_zero, ← hx12, ← revG_succ Gr (by omega)]
    have e : xbs m x + (x 7 - xbs m x) - 1 - x 12 = x 7 - 1 - x 12 := by omega
    rw [e]
    have := hst.2.1
    rw [hx13] at this
    exact slice_fin this
  have kk : ∀ r ∈ [9, 10, 11, 18, 19, 20, 22, 24, 25, 27, 30, 31],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k12 : m'.reg (Fin.ofNat 32 12) = mh.reg (Fin.ofNat 32 29) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 12
  have k13 : m'.reg (Fin.ofNat 32 13) = mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22) :=
    ZesuExec.Fn.Rotate.reg_at hm 13
  have k14 : m'.reg (Fin.ofNat 32 14) = (mh.reg (Fin.ofNat 32 29) - mh.reg (Fin.ofNat 32 22) -
      mh.reg (Fin.ofNat 32 12)) >>> ((BitVec.ofNat 64 1).toNat % 64) := ZesuExec.Fn.Rotate.reg_at hm 14
  have k15 : m'.reg (Fin.ofNat 32 15) = w 0 := ZesuExec.Fn.Rotate.reg_at hm 15
  have k16 : m'.reg (Fin.ofNat 32 16) = mh.reg (Fin.ofNat 32 25) + mh.reg (Fin.ofNat 32 29) * mh.reg (Fin.ofNat 32 27) :=
    ZesuExec.Fn.Rotate.reg_at hm 16
  have g12 : m'.reg (Fin.ofNat 32 12) = w (104 * x 8) := by
    rw [k12, r29, r27, w_mul, Nat.mul_comm]
  have g13 : m'.reg (Fin.ofNat 32 13) = w (x 8 - xbs m x) := by
    rw [k13, r29, r22, w_sub (by omega) (by omega)]
  have g14 : m'.reg (Fin.ofNat 32 14) = w ((x 8 - x 7) / 2) := by
    rw [k14, r29, r22, r12, hd, w_shr1' (by omega)]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hG', cache_fr hk hC, hI, hB, hix, h78, h5, hCh, h87, hx87, rfl⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 9 (by simp)).trans r9, (kk 10 (by simp)).trans r10, (kk 11 (by simp)).trans r11,
        g12, g13, g14, k15, ?_, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, (kk 20 (by simp)).trans r20, (kk 22 (by simp)).trans r22,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 27 (by simp)).trans r27,
        (kk 30 (by simp)).trans r30, (kk 31 (by simp)).trans r31, trivial⟩
      show _ = ip m (x 8 - 1 - 0)
      rw [k16, r25, r29, r27, pm_ip m (by omega) (by omega), Nat.sub_zero]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 22 (by simp)), rN_eq (kk 11 (by simp)),
      rN_w g13 (by omega), rN_w g14 (by omega), rN_w k15 (by omega), show rN 14 mh = x 12 from rN_w r14 (by omega),
      show rN 15 mh = x 13 from rN_w r15 (by omega), show rN 13 mh = (x 7 - xbs m x) / 2 from rN_w r13 (by omega),
      show rN 12 mh = x 7 - xbs m x from rN_w r12 (by omega),
      show rN 11 mh = x 8 - x 7 from rN_w r11 (by omega), hx13]
    omega
end ZesuExec.Fn.SortBlock.C10553
