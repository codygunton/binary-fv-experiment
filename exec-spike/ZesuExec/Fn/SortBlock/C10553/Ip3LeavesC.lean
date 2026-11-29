import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the drop's merge and copy, leaves (S28, P3; plan 400–407, 424–427)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64 Inv MergeOf Sorted)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000


/-! ## Helpers -/

private theorem w_inj {a b : Nat} (h : w a = w b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [w, BitVec.toNat_ofNat] at this; omega

/-- `x` with variable `i` set to `v`, vanishing from `16` on. -/
private def upd (x : Vars) (i v : Nat) : Vars := fun j => if j = i then v else if j < 16 then x j else 0

private theorem upd_tail {x : Vars} {i v : Nat} (hi : i < 16) : ∀ j, 16 ≤ j → upd x i v j = 0 := fun j hj => by
  simp only [upd]; rw [if_neg (by omega), if_neg (by omega)]

section
variable {m mh : Machine} {x : Vars}

/-- The bounds inside a drop, over the variables' abbreviations. -/
private theorem xd_bounds {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (h : XDrop m mh x F) :
    len m < 2 ^ 26 ∧ xe m x ≤ len m ∧ xa m x ≤ xla m x ∧ xla m x + xll m x ≤ xe m x ∧
      b2e m (x 1) (x 0) (x 3) ≤ xa m x ∧ xb2s m x ≤ b2e m (x 1) (x 0) (x 3) ∧
      (512 < xll m x → xb2s m x + xll m x ≤ b2e m (x 1) (x 0) (x 3)) ∧
      xb2s m x = b2s m (x 1) (x 0) (x 3) ∧ xla m x + xll m x ≤ x 10 ∧ x 10 ≤ xbs m x ∧
      xbs m x ≤ xe m x ∧ xe m x = pe m (x 1) (x 0) (x 2) ∧ xbs m x - x 10 ≤ xK m x ∧ xK m x ≤ xe m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, ⟨hI, -, hix, -⟩, hsp, -⟩ := h
  have hrb := roll_bounds hI hok
  obtain ⟨-, -, hlr, hlK, -, hbe, hbs⟩ := hI.1
  obtain ⟨hs1, hs2, -⟩ := hsp
  refine ⟨len_lt hpre, (pair_bounds hlv hip.2.2).2.2.1, hrb.1, hrb.2.1, hrb.2.2.1,
    hok.2.2.2.2.2.2.2.2.2.1, hrb.2.2.2, rfl, ?_, hs2, ?_, rfl, ?_, ?_⟩
  · have e1 : (xP m x).bs (x 4) (x 6) (x 9) = (xP m x).la (x 4) (x 6) (x 9) + (xP m x).ll (x 9) + x 4 := rfl
    have e2 : xla m x = (xP m x).la (x 4) (x 6) (x 9) := rfl
    have e3 : xll m x = (xP m x).ll (x 9) := rfl
    omega
  · have e1 : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
    have e2 : xe m x = (xP m x).e := rfl
    omega
  · have e1 : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
    have e2 : xK m x = (xP m x).K := rfl
    omega
  · have e2 : xe m x = (xP m x).e := rfl
    have e3 : xK m x = (xP m x).K := rfl
    have : (xP m x).K ≤ ((xP m x).n - x 9) * (xP m x).K := Nat.le_mul_of_pos_left _ (by omega)
    omega

end

section
variable {m mh m' : Machine} {x : Vars} {ss : SState}

private theorem sN_w {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word}
    (hm : (o, v) ∈ L) : sN o m mh = v.toNat := by
  unfold sN; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm)]

private theorem rN_w {r : Nat} {v : Word} (h : mh.reg (Fin.ofNat 32 r) = v) : rN r mh = v.toNat := by
  unfold rN; rw [h]

/-- The drop phases' budget slots. -/
private theorem dropS {ph : I3}
    (hs : SlotsAre mh (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ ph.slots m x))
    (h192 : (192, w (pe m (x 1) (x 0) (x 2))) ∈ ph.slots m x) (h200 : (200, w (x 7)) ∈ ph.slots m x)
    (h208 : (208, w (x 8)) ∈ ph.slots m x) :
    bI0 m mh = 2 ^ 56 * (31 - Nat.log2 (w (lS m (x 1) (x 0))).toNat) + 2 ^ 20 + 2 ^ 53 ∧
      sN 192 m mh = (w (pe m (x 1) (x 0) (x 2))).toNat ∧ sN 296 m mh = (w (xK m x)).toNat ∧
      sN 200 m mh = (w (x 7)).toNat ∧ sN 208 m mh = (w (x 8)).toNat := by
  refine ⟨?_, sN_w hs (by simp [h192]), sN_w hs (by simp [ipSlots]), sN_w hs (by simp [h200]),
    sN_w hs (by simp [h208])⟩
  unfold bI0 slS; rw [MergeInPlace.u64_frame (SlotsAre.get hs (show (280, w (lS m (x 1) (x 0))) ∈ _ by simp [ipSlots]))]

/-- The cache, kept by a run from `SF` that writes only below offset 424. -/
private theorem cache_keepF' (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase_add]
    exact frame_keep_hi hm hr hw hc h (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

end

section
variable {m mh m' : Machine} {env : Env} {ss : SState}

/-- A register the run leaves alone. -/
private theorem keep_r (hm : Match env ss m') {r : Nat} (hr : r < 32 := by decide) (hs : ss.reg r = .var r)
    (hv : env.vars r = mh.reg (Fin.ofNat 32 r)) {v : Word} (h : mh.reg (Fin.ofNat 32 r) = v) :
    m'.reg (Fin.ofNat 32 r) = v := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r hr, hs, Sym.eval_var, hv, h]

end

/-- `p + 104·x` as `ip`-style address. -/
private theorem pw_mul (p : Word) (x : Nat) : p + w 0 + w x * w 104 = p + w (104 * x) := by
  rw [w_mul, Nat.mul_comm, show p + w 0 = p by simp [w]]

private theorem neg_add {a b : Nat} (ha : a < 2 ^ 64) : neg a + w b = w b - w a := by
  apply BitVec.eq_of_toNat_eq; simp only [neg, w, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem slots_tail {mh : Machine} {f : Word} {A B C N : List (Nat × Word)}
    (h : SlotsAre mh f (A ++ C)) (hN : SlotsAre mh f N) (hB : ∀ p ∈ B, p ∈ C ∨ p ∈ N) :
    SlotsAre mh f (A ++ B) :=
  slots_sub (h.append hN) fun p hp => by
    simp only [List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl (Or.inl hp)
    · rcases hB p hp with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

/-- `−c − 1`. -/
private theorem neg_dec {c : Nat} (hc : c + 1 < 2 ^ 64) :
    neg c + BitVec.ofNat 64 18446744073709551615 = neg (c + 1) := by
  unfold neg
  rw [show 2 ^ 64 - c = (2 ^ 64 - (c + 1)) + 1 by omega, ← w_add, BitVec.add_assoc,
    show w 1 + BitVec.ofNat 64 18446744073709551615 = 0 by decide]
  simp

private theorem ip_succ (m : Machine) (e : Nat) : ip m e + BitVec.ofNat 64 104 = ip m (e + 1) := by
  rw [show BitVec.ofNat 64 104 = w 104 from rfl, ip, BitVec.add_assoc, w_add]; rfl

private theorem sub_neg {A B : Nat} (hA : A ≤ B) (hB : B < 2 ^ 64) : w A - w B = neg (B - A) := by
  apply BitVec.eq_of_toNat_eq; simp only [neg, w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem neg_inj {a b : Nat} (h : neg a = neg b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [neg, w, BitVec.toNat_ofNat] at this; omega

private theorem ne_last {A B c : Nat} (hA : A ≤ B) (hB : B < 2 ^ 64) (hc : c + 1 < 2 ^ 64)
    (h : (w A - w B != neg c + BitVec.ofNat 64 18446744073709551615) = true) : B - A ≠ c + 1 := by
  rw [sub_neg hA hB, neg_dec hc] at h
  intro e; rw [e] at h; simp at h

private theorem eq_last {A B c : Nat} (hA : A ≤ B) (hB : B < 2 ^ 64) (hc : c + 1 < 2 ^ 64)
    (h : (w A - w B == neg c + BitVec.ofNat 64 18446744073709551615) = true) : B - A = c + 1 := by
  rw [sub_neg hA hB, neg_dec hc] at h
  simp only [beq_iff_eq] at h
  exact neg_inj h (by omega) hc

private theorem tN_of {mh : Machine} {r a : Nat} (h : mh.reg (Fin.ofNat 32 r) = neg a) (ha : a < 2 ^ 64) :
    tN r mh = a := by
  unfold tN; rw [h]
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · rfl
  · simp only [neg, w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp; omega

private theorem sub_neg_add (a : Nat) {c : Nat} (hc : c < 2 ^ 64) : w a - neg c = w (a + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [neg, w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem w_succ (a : Nat) : w a + BitVec.ofNat 64 1 = w (a + 1) := w_add a 1

private theorem rN_n {mh : Machine} {r v : Nat} (h : mh.reg (Fin.ofNat 32 r) = w v) (hv : v < 2 ^ 64) :
    rN r mh = v := by
  unfold rN; rw [h, w_toNat hv]

section
variable {E : Nat} {key : List Byte → List Byte} {P : RPar} {G : Nat → Nat → Byte} {bs q mn : Nat}

private theorem minTag_lt (h : MinTag E key P G bs q mn)
    (hlt : ltBy key (row E G (bs + q * P.K)) (row E G mn) = true) :
    MinTag E key P G bs (q + 1) (bs + q * P.K) := by
  obtain ⟨i0, hi0, hmn, hall⟩ := h
  refine ⟨q, by omega, rfl, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact MergeInPlace.leBy_trans (MergeInPlace.leBy_of_lt hlt) (hall i hc)
  · rw [show i = q by omega]; exact MergeInPlace.leBy_refl _

private theorem minTag_nlt (h : MinTag E key P G bs q mn)
    (hlt : ltBy key (row E G (bs + q * P.K)) (row E G mn) = false) :
    MinTag E key P G bs (q + 1) mn := by
  obtain ⟨i0, hi0, hmn, hall⟩ := h
  refine ⟨i0, by omega, hmn, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i q with hc | hc
  · exact hall i hc
  · rw [show i = q by omega]; exact hlt

end

section
variable {m mh : Machine} {x : Vars}

/-- The bounds of a rolling state, over the variables' abbreviations. -/
private theorem xr_bounds {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (h : XRoll m mh x F) :
    len m < 2 ^ 26 ∧ xe m x ≤ len m ∧ 0 < xK m x ∧ xbs m x + (xn m x - x 9) * xK m x = x 6 ∧ x 6 ≤ xe m x ∧
      xe m x = pe m (x 1) (x 0) (x 2) := by
  obtain ⟨G1, Gp, Ch, G, -, -, -, hI, -⟩ := h
  obtain ⟨hK, -, -, -, -, hbe, hbs⟩ := hI.1
  exact ⟨len_lt hpre, (pair_bounds hlv hip.2.2).2.2.1, hK, hbs, hbe, rfl⟩

end

private theorem sN_n {m mh : Machine} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o v : Nat}
    (hm : (o, w v) ∈ L) (hv : v < 2 ^ 64) : sN o m mh = v := by
  rw [sN_w hs hm, w_toNat hv]

/-- The cache across a comparator call. -/
private theorem cache_call {m mh m'' : Machine} (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m'' Ch := by
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [hc.2.1]; exact low_eq h
  exact cacheQ_call h (fun x hx => hp.1.2.1 x (by rw [hfr]; exact hx)) hC

section
variable {m mh m'' : Machine}

/-- The comparator's `Pre` on item `e` (`a0`) and cache element `k` (`a1`). -/
private theorem callIC_pre (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : ItIs m mh G) {e k : Nat} (he : e < len m) (hk : k < 512)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = cp m k) (hra : RetAligned mh) : BaLessThan.Pre mh := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hdj := h.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have ha1' : mh.reg 11 = frame cfg m + w (424 + 104 * k) := by rw [ha1, cp, cbase_add]
  have t0 : (ip m e + w 80).toNat = (ptr m).toNat + 104 * e + 80 := by
    rw [add_w_add]; have := field_toNat h he (j := 80) (by decide); rw [cfgE] at this; omega
  have t1 : (frame cfg m + w (424 + 104 * k) + w 80).toNat = (frame cfg m).toNat + (424 + 104 * k) + 80 := by
    rw [add_w_add, frame_addr h (by simp only [cfg_fs] at *; omega)]; omega
  refine call_pre_gen h hc ha0 ha1' t0 t1 (by have := field_ok h hI he; rwa [cfgE] at this)
    (field_ok_frame h hc (by simp only [cfg_fs] at *; omega)) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

/-- After the comparator on item `e` (`a0`) and cache element `k` (`a1`). -/
private theorem callIC_post (h : Pre cfg m) (hc : Common cfg m mh)
    {G Ch : Nat → Nat → Byte} (hI : ItIs m mh G) (hC : CacheIs m mh Ch) {e k : Nat} (he : e < len m)
    (hk : k < 512) (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = cp m k)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ ItIs m m'' G ∧ CacheIs m m'' Ch ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G e) (row cfg.E Ch k)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  have hq := call_post_gen h hc hp
  refine ⟨hq.1, hI.keep fun e' he' o ho => hq.2.1 _ (fun hx => items_not_stack h (in_items h he' ho)
      (in_low_208 hx)), cacheQ_call h hq.2.1 hC, ?_, hq.2.2.2.1, hq.2.2.2.2⟩
  rw [hq.2.2.1, ha0, ha1]
  have k1 := key_at hI he
  have k2 := key_at hC hk
  rw [show ip m e = ptr m + w (cfg.E * e) by rw [cfgE], k1, show cp m k = cbase m + w (cfg.E * k) by rw [cfgE], k2]
  rfl

end

-- infeasible (arithmetic)
theorem B10553.leaf_8007b964_0 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves 0x8007b964)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w 1 := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, s248, Sym.eval_lit, beq_iff_eq] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_8007b964_1 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves 0x8007b964)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w 1 := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, s248, Sym.eval_lit, beq_iff_eq] at c1
  exact absurd c1 (by decide)

-- infeasible (distinct keys)
theorem B10553.leaf_8007b48c_4 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves 0x8007b48c)[4]! := by
  leaf_intro
  intro m mh hA hc
  exfalso
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s216 : (Sym.init 2 216 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xb2s m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have s256 : (Sym.init 2 256 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xP m x).b2e :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have r5 : mh.reg (Fin.ofNat 32 5) = w (xla m x + xll m x) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  clear hA hc
  simp only [I3.env, SBool.eval, s216, s256, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval, beq_iff_eq] at c2 c3
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  change (!BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64) = true at c2
  rw [r5, r19, w_sub (by omega) (by omega)] at c2
  have e3 := w_inj c3 (by omega) (by omega)
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
  omega

-- infeasible (distinct keys)
theorem B10553.leaf_8007b48c_5 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves 0x8007b48c)[5]! := by
  leaf_intro
  intro m mh hA hc
  exfalso
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s216 : (Sym.init 2 216 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xb2s m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have s256 : (Sym.init 2 256 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xP m x).b2e :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have r5 : mh.reg (Fin.ofNat 32 5) = w (xla m x + xll m x) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  clear hA hc
  simp only [I3.env, SBool.eval, s216, s256, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval, beq_iff_eq] at c2 c3
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  change (!BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64) = true at c2
  rw [r5, r19, w_sub (by omega) (by omega)] at c2
  have e3 := w_inj c3 (by omega) (by omega)
  rw [show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
  omega

theorem B10553.leaf_8007b958_0 : LeafGoal B10553.plan B10553.plan.cuts[425]! (B10553.plan.leaves 0x8007b958)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  have hS := dropS (ph := .b958) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have q24 := rN_w (regsAre_get hR (show (24, w (x 10)) ∈ I3.regs m x .b958 by simp [I3.regs]))
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hR' := regs_run_keep hm' (by rfl) hR
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; show (Sym.init 0 320 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots])
  have hS' := dropS (ph := .b964) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have p24 := rN_w (regsAre_get hR' (show (24, w (x 10)) ∈ I3.regs m x .b958 by simp [I3.regs]))
  have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P] at hP ⊢
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, -, hM⟩ := hP
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, hM⟩
    · simp only [I3.regs, RegsAre] at hR' ⊢
      exact ⟨hR'.1, hR'.2.1, hR'.2.2.1, hR'.2.2.2.1, hR'.2.2.2.2.1, hR'.2.2.2.2.2.1, hR'.2.2.2.2.2.2.1,
        hR'.2.2.2.2.2.2.2.1, hR'.2.2.2.2.2.2.2.2.1, g29, trivial⟩
  · simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, s344, t344]
    omega

theorem B10553.leaf_8007b4fc_0 : LeafGoal B10553.plan B10553.plan.cuts[401]! (B10553.plan.leaves 0x8007b4fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b4fc) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have r5 : mh.reg (Fin.ofNat 32 5) = w (xla m x + xll m x + x 13) := regsAre_get hR (by simp [I3.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r13 : mh.reg (Fin.ofNat 32 13) = neg (x 10) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have f336 : FrameU64 m' (frame cfg m) 336 (w (xla m x + xll m x + x 13)) :=
    frameU64_val hm' (by decide) (sv := .var 5) rfl (by decide) (by rw [Sym.eval_var, v 5 (by decide), r5])
  have f400 : FrameU64 m' (frame cfg m) 400 (w (x 12)) :=
    frameU64_val hm' (by decide) (sv := .var 11) rfl (by decide) (by rw [Sym.eval_var, v 11 (by decide), r11])
  have hN : SlotsAre m' (frame cfg m) [(336, w (xla m x + xll m x + x 13)), (400, w (x 12))] := ⟨f336, f400, trivial⟩
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b540) :=
    slots_tail hsl' hN (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have g10 : m'.reg (Fin.ofNat 32 10) = neg 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; rfl
  have g21 : m'.reg (Fin.ofNat 32 21) = cp m (x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]
    show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 11) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, v 11 (by decide), v 27 (by decide), r11, r27]
    rw [show (envF cfg m mh).base 0 = frame cfg m by simp [envF, entryEnv, Env.base],
      show BitVec.ofInt 64 424 = w 424 from rfl, w_mul, Nat.mul_comm]; rfl
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, pw_mul]; rfl
  have g23 : m'.reg (Fin.ofNat 32 23) = ip m (xla m x + xll m x + x 13 + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 5) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 5 (by decide), v 27 (by decide),
      r9, r5, r27, pw_mul]; rfl
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xla m x + xll m x + x 13) - w (x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]
    show (Sym.bin .add (.var 13) (.var 5)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 13 (by decide), v 5 (by decide), r13, r5]
    exact neg_add (by omega)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 14 0) (upd_tail (by decide)) hpre he hst.1 hlv hip
      hsl2 ?_ ?_
    · simp only [I3.P] at hP ⊢
      obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4, h5⟩ := hP
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, h1, h2, h3, h4, h5⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10, keep_r hm' (by decide) rfl (v 18 (by decide)) (show mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) from regsAre_get hR (by simp [I3.regs])),
        keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) (show mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) from regsAre_get hR (by simp [I3.regs])), g21, g22, g23,
        keep_r hm' (by decide) rfl (v 24 (by decide)) r24, g26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b540) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_w (keep_r hm' (by decide) rfl (v 24 (by decide)) r24)
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q24 := rN_w r24
    have q19 := rN_w r19
    have t10 : tN 10 m' = 0 := by unfold tN; rw [g10]; rfl
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, t10]
    omega


theorem B10553.leaf_8007b570_0 : LeafGoal B10553.plan B10553.plan.cuts[404]! (B10553.plan.leaves 0x8007b570)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b570) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = cp m (x 12) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = ip m (xla m x + xll m x + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xla m x + xll m x + x 13) - w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4⟩ := hP
  have hY := h2.2.2.1
  rw [length_rowsAt] at hY
  have c1 := hc _ List.mem_cons_self
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide),
    v 26 (by decide), r25, r26] at c1
  have c1' := ne_last (by omega) (by omega) (by omega) c1
  have hlt : x 13 + (x 14 + 1) < (xY m x (xG3 m x Gr)).length := by rw [length_rowsAt]; omega
  have q25 := tN_of r25 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g10 : m'.reg (Fin.ofNat 32 10) = neg (x 14 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 25) (.lit 18446744073709551615)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide), r25]
    exact neg_dec (by omega)
  have g22 : m'.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + (x 14 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    show (Sym.bin .add (.var 22) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 22 (by decide), r22, ip_succ]; rfl
  have g23 : m'.reg (Fin.ofNat 32 23) = ip m (xla m x + xll m x + x 13 + (x 14 + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]
    show (Sym.bin .add (.var 23) (.lit 104)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 23 (by decide), r23, ip_succ]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 14 (x 14 + 1)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, h1, h2, h3, h4, hlt⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, keep_r hm' (by decide) rfl (v 21 (by decide)) r21, g22, g23,
        keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b540) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_w (keep_r hm' (by decide) rfl (v 24 (by decide)) r24)
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q24 := rN_w r24
    have q19 := rN_w r19
    have t10 := tN_of g10 (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, t10, q25]
    omega

theorem B10553.leaf_8007b570_1 : LeafGoal B10553.plan B10553.plan.cuts[404]! (B10553.plan.leaves 0x8007b570)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b570) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = cp m (x 12) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = ip m (xla m x + xll m x + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xla m x + xll m x + x 13) - w (x 10) := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4⟩ := hP
  have hY := h2.2.2.1
  rw [length_rowsAt] at hY
  have c1 := hc _ List.mem_cons_self
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 25 (by decide),
    v 26 (by decide), r25, r26] at c1
  have c1' := eq_last (by omega) (by omega) (by omega) c1
  have hlt : x 13 + x 14 + 1 = (xY m x (xG3 m x Gr)).length := by rw [length_rowsAt]; omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b92c) :=
    slots_tail hsl' (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have g10 : m'.reg (Fin.ofNat 32 10) = w (x 12) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.init 0 400 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g12 : m'.reg (Fin.ofNat 32 12) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; show (Sym.init 0 240 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g21 : m'.reg (Fin.ofNat 32 21) = w (xK m x - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; show (Sym.init 0 288 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; show (Sym.init 0 296 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.init 0 416 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; show (Sym.init 0 352 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13 + x 14 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 25 (by decide), r19, r25,
      sub_neg_add _ (show x 14 < 2 ^ 64 by omega), w_succ]
  have g19' : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + (x 13 + x 14 + 1)) := by
    rw [g19]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 13 (x 13 + x 14 + 1)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, h1, h2, h3, .inr hlt⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10, g12, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, g19', keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, g23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, g25, g26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b92c) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_n r19 (by omega)
    have q25 := tN_of r25 (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, q25, s344, t344]
    omega

theorem B10553.leaf_8007b594_0 : LeafGoal B10553.plan B10553.plan.cuts[405]! (B10553.plan.leaves 0x8007b594)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b594) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4⟩ := hP
  have hai := h2.2.1
  have hY := h4
  rw [length_rowsAt] at hY
  have c1 := hc _ List.mem_cons_self
  clear hc
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (x 12) := slot_init hsl (by simp [I3.slots, ipSlots])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = w (xll m x) := slot_init hsl (by simp [I3.slots, ipSlots])
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s400, s240, w_succ] at c1
  have c1' : x 12 + 1 ≠ xll m x := fun e => by rw [e] at c1; simp at c1
  have hlt : x 12 + 1 < xll m x := by omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b4fc) :=
    slots_tail hsl' (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have g13 : m'.reg (Fin.ofNat 32 13) = neg (x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; show (Sym.init 0 392 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13 + x 14 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 25 (by decide), r19, r25,
      sub_neg_add _ (show x 14 < 2 ^ 64 by omega), w_succ]
  have g5 : m'.reg (Fin.ofNat 32 5) = w (xla m x + xll m x + (x 13 + x 14)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 5]
    show (Sym.bin .sub (.init 0 336 8) (.var 25)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), r25,
      slot_init hsl (show (336, w (xla m x + xll m x + x 13)) ∈ _ by simp [I3.slots]),
      sub_neg_add _ (show x 14 < 2 ^ 64 by omega), Nat.add_assoc]
  have g11 : m'.reg (Fin.ofNat 32 11) = w (x 12 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.init 0 400 8) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s400, w_succ]
  have g19' : m'.reg (Fin.ofNat 32 19) = w (xla m x + (x 12 + 1) + (x 13 + x 14)) := by
    rw [g19]; congr 1; omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd (upd x 12 (x 12 + 1)) 13 (x 13 + x 14)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, h1, h2, h3, hlt, h4⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨g5, keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g11, g13, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, g19', keep_r hm' (by decide) rfl (v 20 (by decide)) r20, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b4fc) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_n r19 (by omega)
    have q25 := tN_of r25 (by omega)
    have p19 := rN_n (show m'.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13 + x 14 + 1) from g19) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, q25, s344, t344, p19]
    omega

theorem B10553.leaf_8007b594_1 : LeafGoal B10553.plan B10553.plan.cuts[405]! (B10553.plan.leaves 0x8007b594)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b594) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4⟩ := hP
  have hai := h2.2.1
  have hY := h4
  rw [length_rowsAt] at hY
  have c1 := hc _ List.mem_cons_self
  clear hc
  have s400 : (Sym.init 0 400 8).eval (envF cfg m mh) = w (x 12) := slot_init hsl (by simp [I3.slots, ipSlots])
  have s240 : (Sym.init 0 240 8).eval (envF cfg m mh) = w (xll m x) := slot_init hsl (by simp [I3.slots, ipSlots])
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s400, s240, w_succ] at c1
  have c1' : x 12 + 1 = xll m x := w_inj (by simpa using c1) (by omega) (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b92c) :=
    slots_tail hsl' (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have g10 : m'.reg (Fin.ofNat 32 10) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.init 0 240 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g12 : m'.reg (Fin.ofNat 32 12) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]; show (Sym.init 0 240 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g21 : m'.reg (Fin.ofNat 32 21) = w (xK m x - 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; show (Sym.init 0 288 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 23]; show (Sym.init 0 296 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g25 : m'.reg (Fin.ofNat 32 25) = pm m := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.init 0 416 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g26 : m'.reg (Fin.ofNat 32 26) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 26]; show (Sym.init 0 352 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13 + x 14 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]
    show (Sym.bin .add (.bin .sub (.var 19) (.var 25)) (.lit 1)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 19 (by decide), v 25 (by decide), r19, r25,
      sub_neg_add _ (show x 14 < 2 ^ 64 by omega), w_succ]
  have g5 : m'.reg (Fin.ofNat 32 5) = w (xla m x + xll m x + (x 13 + x 14)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 5]
    show (Sym.bin .sub (.init 0 336 8) (.var 25)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 25 (by decide), r25,
      slot_init hsl (show (336, w (xla m x + xll m x + x 13)) ∈ _ by simp [I3.slots]),
      sub_neg_add _ (show x 14 < 2 ^ 64 by omega), Nat.add_assoc]
  have g19' : m'.reg (Fin.ofNat 32 19) = w (xla m x + (x 12 + 1) + (x 13 + x 14)) := by
    rw [g19]; congr 1; omega
  have g10' : m'.reg (Fin.ofNat 32 10) = w (x 12 + 1) := by rw [g10, c1']
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd (upd x 12 (x 12 + 1)) 13 (x 13 + x 14)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, h1, h2, h3, .inl c1'⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10', g12, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, g19', keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, g23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, g25, g26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b92c) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_n r19 (by omega)
    have q25 := tN_of r25 (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, q25, s344, t344]
    omega

theorem B10553.leaf_8007b644_0 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves 0x8007b644)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hS := dropS (ph := .b644) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (104 * xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (x 11) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots, ipSlots])
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hBlk, hix, hdc, hsp, h1, h2, hmt, h10⟩ := hP
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide),
    r22, r23, s408, w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ (xn m x - x 9) * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hK := hb.2.2.1
  have hxa : x 12 * xK m x ≤ xbs m x + x 12 * xK m x := Nat.le_add_left _ _
  have hle := hb.2.2.2.2.1
  have h10b : x 10 ≤ xbs m x := hsp.2.1
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at c2
  have hq : x 12 + 1 = xn m x - x 9 := Nat.eq_of_mul_eq_mul_right hK (by omega)
  have hdiv : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = 1 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x) = xK m x by omega]; exact Nat.div_self hK
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) (xn m x - x 9) (xbs m x + x 12 * xK m x) := by rw [← hq]; exact minTag_lt hmt hlt
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g21 : m'.reg (Fin.ofNat 32 21) = w (xbs m x + x 12 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.bin .add (.var 22) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide), r22, r23, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 11 (xbs m x + x 12 * xK m x)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, cache_keepF' hm' (by decide) (by decide) hcom hpre hC,
        ⟨hI, hBlk, hix, hdc⟩, hsp, hmt', rfl, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b410) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_w r19
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q22 := rN_n r22 (by omega)
    have p22 := rN_n g22 (by omega)
    have q408 := sN_n hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have p408 := sN_n hsl' (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have q296 := sN_n hsl (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    have p296 := sN_n hsl' (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q408, q296, p296, q22]
    rw [hdiv]
    omega

theorem B10553.leaf_8007b644_1 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves 0x8007b644)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hS := dropS (ph := .b644) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (104 * xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (x 11) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots, ipSlots])
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hBlk, hix, hdc, hsp, h1, h2, hmt, h10⟩ := hP
  have hlt := res_ne h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide),
    r22, r23, s408, w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ (xn m x - x 9) * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hK := hb.2.2.1
  have hxa : x 12 * xK m x ≤ xbs m x + x 12 * xK m x := Nat.le_add_left _ _
  have hle := hb.2.2.2.2.1
  have h10b : x 10 ≤ xbs m x := hsp.2.1
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at c2
  have hq : x 12 + 1 < xn m x - x 9 := Nat.lt_of_mul_lt_mul_right (a := xK m x) (by omega)
  have e1 : (xn m x - x 9 - x 12) * xK m x + x 12 * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (xn m x - x 9 - x 12 - 1) * xK m x + (x 12 + 1) * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have hd1 : x 6 - (xbs m x + x 12 * xK m x) = (xn m x - x 9 - x 12) * xK m x := by
    rw [← hb.2.2.2.1, ← e1]; omega
  have hd2 : x 6 - (xbs m x + x 12 * xK m x + xK m x) = (xn m x - x 9 - x 12 - 1) * xK m x := by
    rw [← hb.2.2.2.1, ← e2, hm2]; omega
  have hdiv : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = xn m x - x 9 - x 12 := by
    rw [hd1]; exact Nat.mul_div_cancel _ hK
  have hdiv2 : (x 6 - (xbs m x + x 12 * xK m x + xK m x)) / xK m x = xn m x - x 9 - x 12 - 1 := by
    rw [hd2]; exact Nat.mul_div_cancel _ hK
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12 + 1) (xbs m x + x 12 * xK m x) := minTag_lt hmt hlt
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g21 : m'.reg (Fin.ofNat 32 21) = w (xbs m x + x 12 * xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 21]; show (Sym.var 22).eval _ = _
    rw [Sym.eval_var, v 22 (by decide), r22]
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.bin .add (.var 22) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide), r22, r23, w_add]
  have g22' : m'.reg (Fin.ofNat 32 22) = w (xbs m x + (x 12 + 1) * xK m x) := by
    rw [g22, hm2, Nat.add_assoc]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd (upd x 11 (xbs m x + x 12 * xK m x)) 12 (x 12 + 1)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, cache_keepF' hm' (by decide) (by decide) hcom hpre hC,
        hI, hBlk, hix, hdc, hsp, (show 1 ≤ x 12 + 1 by omega), hq, hmt'⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, g22', keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b62c) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_w r19
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q22 := rN_n r22 (by omega)
    have p22 := rN_n g22 (by omega)
    have q408 := sN_n hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have p408 := sN_n hsl' (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have q296 := sN_n hsl (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    have p296 := sN_n hsl' (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q408, q296, p296, q22]
    rw [p408, p22, hdiv, hdiv2]
    generalize xn m x = N at hq ⊢
    omega

theorem B10553.leaf_8007b644_2 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves 0x8007b644)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hS := dropS (ph := .b644) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (104 * xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (x 11) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots, ipSlots])
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hBlk, hix, hdc, hsp, h1, h2, hmt, h10⟩ := hP
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide),
    r22, r23, s408, w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ (xn m x - x 9) * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hK := hb.2.2.1
  have hxa : x 12 * xK m x ≤ xbs m x + x 12 * xK m x := Nat.le_add_left _ _
  have hle := hb.2.2.2.2.1
  have h10b : x 10 ≤ xbs m x := hsp.2.1
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at c2
  have hq : x 12 + 1 = xn m x - x 9 := Nat.eq_of_mul_eq_mul_right hK (by omega)
  have hdiv : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = 1 := by
    rw [show x 6 - (xbs m x + x 12 * xK m x) = xK m x by omega]; exact Nat.div_self hK
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) (xn m x - x 9) (x 11) := by rw [← hq]; exact minTag_nlt hmt hlt
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g21 := keep_r hm' (by decide) rfl (v 21 (by decide)) r21
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.bin .add (.var 22) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide), r22, r23, w_add]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, cache_keepF' hm' (by decide) (by decide) hcom hpre hC,
        ⟨hI, hBlk, hix, hdc⟩, hsp, hmt', rfl, rfl⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b410) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_w r19
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q22 := rN_n r22 (by omega)
    have p22 := rN_n g22 (by omega)
    have q408 := sN_n hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have p408 := sN_n hsl' (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have q296 := sN_n hsl (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    have p296 := sN_n hsl' (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q408, q296, p296, q22]
    rw [hdiv]
    omega

theorem B10553.leaf_8007b644_3 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves 0x8007b644)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hS := dropS (ph := .b644) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (104 * xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (x 11) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots, ipSlots])
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hBlk, hix, hdc, hsp, h1, h2, hmt, h10⟩ := hP
  have hlt := res_eq h10 (by simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envF, entryEnv] using hc _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide),
    r22, r23, s408, w_add] at c2
  have hm1 : (x 12 + 1) * xK m x ≤ (xn m x - x 9) * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  have hK := hb.2.2.1
  have hxa : x 12 * xK m x ≤ xbs m x + x 12 * xK m x := Nat.le_add_left _ _
  have hle := hb.2.2.2.2.1
  have h10b : x 10 ≤ xbs m x := hsp.2.1
  rw [w_ult (by omega) (by omega)] at c2
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at c2
  have hq : x 12 + 1 < xn m x - x 9 := Nat.lt_of_mul_lt_mul_right (a := xK m x) (by omega)
  have e1 : (xn m x - x 9 - x 12) * xK m x + x 12 * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (xn m x - x 9 - x 12 - 1) * xK m x + (x 12 + 1) * xK m x = (xn m x - x 9) * xK m x := by
    rw [← Nat.add_mul]; congr 1; omega
  have hd1 : x 6 - (xbs m x + x 12 * xK m x) = (xn m x - x 9 - x 12) * xK m x := by
    rw [← hb.2.2.2.1, ← e1]; omega
  have hd2 : x 6 - (xbs m x + x 12 * xK m x + xK m x) = (xn m x - x 9 - x 12 - 1) * xK m x := by
    rw [← hb.2.2.2.1, ← e2, hm2]; omega
  have hdiv : (x 6 - (xbs m x + x 12 * xK m x)) / xK m x = xn m x - x 9 - x 12 := by
    rw [hd1]; exact Nat.mul_div_cancel _ hK
  have hdiv2 : (x 6 - (xbs m x + x 12 * xK m x + xK m x)) / xK m x = xn m x - x 9 - x 12 - 1 := by
    rw [hd2]; exact Nat.mul_div_cancel _ hK
  have hmt' : MinTag cfg.E cfg.key (xP m x) G (xbs m x) (x 12 + 1) (x 11) := minTag_nlt hmt hlt
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g21 := keep_r hm' (by decide) rfl (v 21 (by decide)) r21
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.bin .add (.var 22) (.var 23)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 22 (by decide), v 23 (by decide), r22, r23, w_add]
  have g22' : m'.reg (Fin.ofNat 32 22) = w (xbs m x + (x 12 + 1) * xK m x) := by
    rw [g22, hm2, Nat.add_assoc]
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 12 (x 12 + 1)) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl' ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, cache_keepF' hm' (by decide) (by decide) hcom hpre hC,
        hI, hBlk, hix, hdc, hsp, (show 1 ≤ x 12 + 1 by omega), hq, hmt'⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, g21, g22', keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  · have hS' := dropS (ph := .b62c) hsl' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p24 := rN_n (keep_r hm' (by decide) rfl (v 24 (by decide)) r24) (by omega)
    have q19 := rN_w r19
    have p19 := rN_w (keep_r hm' (by decide) rfl (v 19 (by decide)) r19)
    have q22 := rN_n r22 (by omega)
    have p22 := rN_n g22 (by omega)
    have q408 := sN_n hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have p408 := sN_n hsl' (show (408, w (x 6)) ∈ _ by simp [I3.slots]) (by omega)
    have q296 := sN_n hsl (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    have p296 := sN_n hsl' (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q408, q296, p296, q22]
    rw [p408, p22, hdiv, hdiv2]
    generalize xn m x = N at hq ⊢
    omega

theorem B10553.leaf_8007b964_2 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves 0x8007b964)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b964) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (xK m x - 1) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have r29 : mh.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, hM⟩ := hP
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21] at c2
  have hK1 : 512 < xK m x := by
    rw [show (BitVec.ofNat 64 512) = w 512 from rfl, w_ult (by omega) (by decide)] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c2
    omega
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .baf4) :=
    slots_tail hsl' (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have g10 : m'.reg (Fin.ofNat 32 10) = ip m (xb2s m x + 0) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; show (Sym.init 0 368 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; show (Sym.init 0 344 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x - x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.init 0 304 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots, ipSlots, lvSlots])
  have g13 : m'.reg (Fin.ofNat 32 13) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 13]; rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 12 0) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt,
        G, hM, (bswapG_zero G _ _).symm, hK1, (show 0 < xK m x by omega)⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10, g13, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, g19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, keep_r hm' (by decide) rfl (v 21 (by decide)) r21, g22, keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, keep_r hm' (by decide) rfl (v 29 (by decide)) r29, trivial⟩
  · have hS' := dropS (ph := .baf4) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have q24 := rN_n r24 (by omega)
    have p19 := rN_n g19 (by omega)
    have p22 := rN_n g22 (by omega)
    have p13 : rN 13 m' = 0 := by unfold rN; rw [g13]; rfl
    have q344 := sN_n hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots]) (by omega)
    have q296 := sN_n hsl (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    have p296 := sN_n hsl2 (show (296, w (xK m x)) ∈ _ by simp [ipSlots]) (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p19, p22, p13, q344, q296, p296, show xbs m x - (xbs m x - x 10) = x 10 by omega]
    omega

theorem B10553.leaf_8007b62c_0 : LeafGoal B10553.plan B10553.plan.cuts[406]! (B10553.plan.leaves 0x8007b62c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hS := dropS (ph := .b62c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = w (104 * xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (x 11) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x + x 12 * xK m x) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hC, hI, hBlk, hix, hdc, hsp, h1, h2, hmt⟩ := hP
  have hK := hb.2.2.1
  have hle := hb.2.2.2.2.1
  have hm1 : (x 12 + 1) * xK m x ≤ (xn m x - x 9) * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (x 12 + 1) * xK m x = x 12 * xK m x + xK m x := Nat.succ_mul _ _
  obtain ⟨i0, hi0, hmn, hall⟩ := hmt
  have hne : x 12 * xK m x ≠ i0 * xK m x := fun e => by
    have := Nat.eq_of_mul_eq_mul_right hK e; omega
  have hi0K : i0 * xK m x ≤ x 12 * xK m x := Nat.mul_le_mul_right _ (by omega)
  have hmn' : x 11 = xbs m x + i0 * xK m x := hmn
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hR' : RegsAre m' (I3.regs m x .b62c) := regs_run_keep hm' (by rfl) hR
  have g1 : m'.reg (Fin.ofNat 32 1) = w 0x8007b644 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xbs m x + x 12 * xK m x)) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 22) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 22 (by decide), v 27 (by decide),
      r9, r22, r27, pw_mul, cfgE]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * x 11) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 21) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 21 (by decide), v 27 (by decide),
      r9, r21, r27, pw_mul, cfgE]
  have hG' := hG.keep hst.2
  have hC' := cache_keepF' hm' (by decide) (by decide) hcom hpre hC
  have e1lt : xbs m x + x 12 * xK m x < len m := by omega
  have e0lt : x 11 < len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact call_pre hpre hst.1 hG' e1lt e0lt (by omega) g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := call_post hpre hst.1 hG' e1lt e0lt g10 g11 hpost
  · rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · refine i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq'.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq'.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ (regsW_call hq'.2.2.2.2 rfl hR')
    simp only [I3.P]
    exact ⟨G1, Gp, Ch, G, hctx, hq'.2.1, cache_call hpre hst.1 hpost hC', hI, hBlk, hix, hdc, hsp, h1, h2,
      ⟨i0, hi0, hmn, hall⟩, hq'.2.2.1⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2 rfl hR'
    have hS' := dropS (ph := .b644) hsl'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl'' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p408 := sN_w hsl'' (show (408, w (x 6)) ∈ _ by simp [I3.slots])
    have q408 := sN_w hsl (show (408, w (x 6)) ∈ _ by simp [I3.slots])
    have p24 := rN_w (regsAre_get hR'' (show (24, w (x 10)) ∈ I3.regs m x .b62c by simp [I3.regs]))
    have p19 := rN_w (regsAre_get hR'' (show (19, w (xla m x)) ∈ I3.regs m x .b62c by simp [I3.regs]))
    have p22 := rN_w (regsAre_get hR'' (show (22, w (xbs m x + x 12 * xK m x)) ∈ I3.regs m x .b62c by simp [I3.regs]))
    have q24 := rN_w r24
    have q19 := rN_w r19
    have q22 := rN_w r22
    simp only [I3.bud, bF, ltC, BaLessThan.bound]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, q22, p22, s344, t344, p408, q408]
    omega

theorem B10553.leaf_8007b540_0 : LeafGoal B10553.plan B10553.plan.cuts[402]! (B10553.plan.leaves 0x8007b540)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b540) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r10 : mh.reg (Fin.ofNat 32 10) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = cp m (x 12) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = ip m (xla m x + xll m x + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xla m x + xll m x + x 13) - w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, h2, h3, h4, h5⟩ := hP
  have hY := h5
  rw [length_rowsAt] at hY
  have hel : xla m x + xll m x + x 13 + x 14 < len m := by omega
  have hk : x 12 < 512 := by omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w 0x8007b554 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (xla m x + xll m x + x 13 + x 14) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 23).eval _ = _
    rw [Sym.eval_var, v 23 (by decide), r23]
  have g11 : m'.reg 11 = cp m (x 12) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval _ = _
    rw [Sym.eval_var, v 21 (by decide), r21]
  have g25 : m'.reg (Fin.ofNat 32 25) = neg (x 14) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 25]; show (Sym.var 10).eval _ = _
    rw [Sym.eval_var, v 10 (by decide), r10]
  have hR' : RegsAre m' (I3.regs m x .b554) := by
    simp only [I3.regs, RegsAre]
    exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19, keep_r hm' (by decide) rfl (v 20 (by decide)) r20, keep_r hm' (by decide) rfl (v 21 (by decide)) r21, keep_r hm' (by decide) rfl (v 22 (by decide)) r22, keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 24 (by decide)) r24, g25, keep_r hm' (by decide) rfl (v 26 (by decide)) r26, keep_r hm' (by decide) rfl (v 27 (by decide)) r27, trivial⟩
  have hG' := hG.keep hst.2
  have hC' := cache_keepF' hm' (by decide) (by decide) hcom hpre hC
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callIC_pre hpre hst.1 hG' hel hk g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq' := callIC_post hpre hst.1 hG' hC' hel hk g10 g11 hpost
  · rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · refine i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq'.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq'.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ (regsW_call hq'.2.2.2.2.2 rfl hR')
    simp only [I3.P]
    exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hq'.2.1, hq'.2.2.1, hdp, hsp, hmt, h1, h2, h3, h4, h5, hq'.2.2.2.1⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq'.2.2.2.2.2 rfl hR'
    have hS' := dropS (ph := .b554) hsl'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hsl'' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_w (regsAre_get hR'' (show (24, w (x 10)) ∈ I3.regs m x .b554 by simp [I3.regs]))
    have p19 := rN_w (regsAre_get hR'' (show (19, w (xla m x + x 12 + x 13)) ∈ I3.regs m x .b554 by simp [I3.regs]))
    have p25 := tN_of (regsAre_get hR'' (show (25, neg (x 14)) ∈ I3.regs m x .b554 by simp [I3.regs])) (by omega)
    have q24 := rN_w r24
    have q19 := rN_w r19
    have q10 := tN_of r10 (by omega)
    simp only [I3.bud, bF, ltC, BaLessThan.bound]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, q10, p25, s344, t344]
    omega


end ZesuExec.Fn.SortBlock.C10553
