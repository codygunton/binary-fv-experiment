import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_10553`: the drop's merge and copy, leaves (S28, P3; plan 400–407, 424–427)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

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

/-- Block `ix` lies in the pair inside a drop. -/
private theorem xd_bsK {m mh : Machine} {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (h : XDrop m mh x F) : xbs m x + xK m x ≤ xe m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, -, -, ⟨hI, -, hix, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, hbe, hbs⟩ := hI.1
  have e1 : xbs m x = (xP m x).bs (x 4) (x 6) (x 9) := rfl
  have e2 : xe m x = (xP m x).e := rfl
  have e3 : xK m x = (xP m x).K := rfl
  have : (xP m x).K ≤ ((xP m x).n - x 9) * (xP m x).K := Nat.le_mul_of_pos_left _ (by omega)
  omega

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
private theorem sN_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {o : Nat} (ho : o + 8 ≤ cfg.fs) : sN o m m' = sN o m mh := by
  unfold sN MergeInPlace.u64
  rw [byteList_congr o 8 fun j _ hj => by rw [hk j (by omega)]]

private theorem bI0_keep (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    bI0 m m' = bI0 m mh := by
  have := sN_keep hk (o := 280) (by simp [cfg_fs])
  unfold sN at this
  simp only [bI0, slS, this]

private theorem rN_eq {r r' : Nat} (h : m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r')) :
    rN r m' = rN r' mh := by
  simp only [rN, h]

/-- The cache across a step that keeps every frame byte. -/
private theorem cache_fr {Ch : Nat → Nat → Byte}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (h : CacheIs m mh Ch) : CacheIs m m' Ch :=
  h.keep fun e he o ho => by
    unfold cbase; rw [add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

end

/-- Inside a drop: block `ix`'s tag slot lies below `blockA.start`, `K > 0`. -/
private theorem xd_ix {m mh : Machine} {x : Vars} {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (h : XDrop m mh x F) : x 9 < xa m x ∧ 0 < xK m x := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, ⟨-, -, hix, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, hK, -, -, hna, -⟩ := hok
  exact ⟨Nat.lt_of_lt_of_le hix hna, hK⟩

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
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = cp m k) (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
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
theorem B10553.leaf_4a94_0 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves addr% B10553 + 0x4a94)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w 1 := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, s248, Sym.eval_lit, beq_iff_eq] at c1
  exact absurd c1 (by decide)

-- infeasible (arithmetic)
theorem B10553.leaf_4a94_1 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves addr% B10553 + 0x4a94)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have s248 : (Sym.init 0 248 8).eval (envF cfg m mh) = w 1 := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, s248, Sym.eval_lit, beq_iff_eq] at c1
  exact absurd c1 (by decide)

-- infeasible (distinct keys)
theorem B10553.leaf_45bc_4 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[4]! := by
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
theorem B10553.leaf_45bc_5 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[5]! := by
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

theorem B10553.leaf_4a88_0 : LeafGoal B10553.plan B10553.plan.cuts[425]! (B10553.plan.leaves addr% B10553 + 0x4a88)[0]! := by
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

theorem B10553.leaf_462c_0 : LeafGoal B10553.plan B10553.plan.cuts[401]! (B10553.plan.leaves addr% B10553 + 0x462c)[0]! := by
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


theorem B10553.leaf_46a0_0 : LeafGoal B10553.plan B10553.plan.cuts[404]! (B10553.plan.leaves addr% B10553 + 0x46a0)[0]! := by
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

theorem B10553.leaf_46a0_1 : LeafGoal B10553.plan B10553.plan.cuts[404]! (B10553.plan.leaves addr% B10553 + 0x46a0)[1]! := by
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

theorem B10553.leaf_46c4_0 : LeafGoal B10553.plan B10553.plan.cuts[405]! (B10553.plan.leaves addr% B10553 + 0x46c4)[0]! := by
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

theorem B10553.leaf_46c4_1 : LeafGoal B10553.plan B10553.plan.cuts[405]! (B10553.plan.leaves addr% B10553 + 0x46c4)[1]! := by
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

theorem B10553.leaf_4774_0 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves addr% B10553 + 0x4774)[0]! := by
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

theorem B10553.leaf_4774_1 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves addr% B10553 + 0x4774)[1]! := by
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

theorem B10553.leaf_4774_2 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves addr% B10553 + 0x4774)[2]! := by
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

theorem B10553.leaf_4774_3 : LeafGoal B10553.plan B10553.plan.cuts[407]! (B10553.plan.leaves addr% B10553 + 0x4774)[3]! := by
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

theorem B10553.leaf_4a94_2 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves addr% B10553 + 0x4a94)[2]! := by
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

theorem B10553.leaf_475c_0 : LeafGoal B10553.plan B10553.plan.cuts[406]! (B10553.plan.leaves addr% B10553 + 0x475c)[0]! := by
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x4774 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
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

theorem B10553.leaf_4670_0 : LeafGoal B10553.plan B10553.plan.cuts[402]! (B10553.plan.leaves addr% B10553 + 0x4670)[0]! := by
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
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x4684 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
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

/-! ## The end of the drop's tag byte loop (`B10553+0x45bc`, `SBK` with frame stores) -/

section
variable {m mh m' : Machine} {lS : SState} {r0 r1 : Nat} {k0 k1 : Option Nat}

/-- A frame byte at or above `lo`, which no frame write of a byte-loop run reaches, is kept. -/
private theorem frBK_hi {lo : Nat} (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : 2 < lS.regions.length)
    (hw : (lS.mem.all fun x => x.r != 2 || decide (x.off + x.n ≤ lo)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {j : Nat} (hj : lo ≤ j) (hjf : j < cfg.fs) :
    m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hb : (envBK cfg r0 k0 r1 k1 m mh).base 2 = frame cfg m := by simp [envBK, entryEnv, Env.base]
  have hp : (mh.mem (frame cfg m + w j)).isSome := by
    rw [frame_eq_low h hjf]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at hjf ⊢; omega)
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hp
  rw [← hb, hm.mem 2 j hr (by simp [envBK, entryEnv, Env.size, cfg_fs] at hjf ⊢; omega)]
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by
    have := List.all_eq_true.mp hw x hx
    simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    omega]
  show some ((mh.mem ((envBK cfg r0 k0 r1 k1 m mh).base 2 + w j)).getD 0) = _
  rw [hb, hb']; rfl

private theorem frBK_val (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : 2 < lS.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : slotR 2 off lS.mem = .val sv) (hfs : off + 8 ≤ 54800)
    (hv : sv.eval (envBK cfg r0 k0 r1 k1 m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envBK cfg r0 k0 r1 k1 m mh).base 2 = frame cfg m := by simp [envBK, entryEnv, Env.base]
  rw [← hb, hm.mem 2 (off + t) hr (by simp [envBK, entryEnv, Env.size, cfg_fs]; omega),
    slotR_val hsl ht, hv]

private theorem frBK_keep (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : 2 < lS.regions.length)
    {off : Nat} {v : Word} (hk : slotR 2 off lS.mem = .keep) (hfs : off + 8 ≤ 54800)
    (h : FrameU64 mh (frame cfg m) off v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envBK cfg r0 k0 r1 k1 m mh).base 2 = frame cfg m := by simp [envBK, entryEnv, Env.base]
  rw [← hb, hm.mem 2 (off + t) hr (by simp [envBK, entryEnv, Env.size, cfg_fs]; omega),
    slotR_keep hk ht]
  show some ((mh.mem ((envBK cfg r0 k0 r1 k1 m mh).base 2 + w (off + t))).getD 0) = _
  rw [hb, h t ht]; rfl

/-- The slots a byte-loop run does not write. -/
private theorem slotsBK_keep (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : 2 < lS.regions.length) :
    ∀ {L : List (Nat × Word)},
      (L.all fun p => (match slotR 2 p.1 lS.mem with | .keep => true | _ => false) &&
        decide (p.1 + 8 ≤ 54800)) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hs : slotR 2 o lS.mem = .keep := by split at hk1 <;> simp_all
    exact ⟨frBK_keep hm hr hs hk2 h1, slotsBK_keep hm hr (by simpa using hk3) h2⟩

/-- The last byte of an exchange of items `a`, `b` in a byte loop (`SBK`), the run also storing
frame slots below the cache. -/
private theorem stepBKf {a b k : Nat} {G : Nat → Nat → Byte}
    (h : Pre cfg m) (hc : Common cfg m mh) (ha : a < len m) (hb : b < len m) (hab : a ≠ b)
    (hk : k < cfg.E) (hs : SliceIs cfg.E (len m) (ptr m) mh (xchB a b k G))
    (hx : bkAddr mh r0 k0 = ptr m + w (cfg.E * a + k)) (hy : bkAddr mh r1 k1 = ptr m + w (cfg.E * b + k))
    (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : lS.regions.length = 3)
    (hw0 : lS.mem.filter (fun x => x.r == 0) = [⟨0, 0, 1, .init 1 0 1⟩])
    (hw1 : lS.mem.filter (fun x => x.r == 1) = [⟨1, 0, 1, .init 0 0 1⟩])
    (hw : (lS.mem.all fun x => x.r != 2 || decide (x.off + x.n ≤ 424)) = true)
    (hso : SameOutside (InWritable (envBK cfg r0 k0 r1 k1 m mh) (SBK cfg r0 k0 r1 k1)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (xchB a b (k + 1) G) := by
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have h00 : BitVec.ofNat 64 0 = 0#64 := rfl
  have hbt : ∀ b : Byte, byteOf (Machine.ofBytesLE [b]) 0 = b := fun b =>
    byteOf_ofBytesLE [b] (by simp) 0 (by simp)
  have m0 := hm.mem 0 0 (by omega) (by simp [envBK, entryEnv, Env.size])
  have m1 := hm.mem 1 0 (by omega) (by simp [envBK, entryEnv, Env.size])
  rw [memByte_filter, hw0] at m0
  rw [memByte_filter, hw1] at m1
  have e0 : m'.mem (bkAddr mh r0 k0) = some ((mh.mem (bkAddr mh r1 k1)).getD 0) := by
    simpa [memByte, Write.covers, Sym.eval, byteList, hbt, envBK, entryEnv, Env.base, Env.byte0, h00] using m0
  have e1 : m'.mem (bkAddr mh r1 k1) = some ((mh.mem (bkAddr mh r0 k0)).getD 0) := by
    simpa [memByte, Write.covers, Sym.eval, byteList, hbt, envBK, entryEnv, Env.base, Env.byte0, h00] using m1
  have hkept : ∀ j ∈ savedOffs cfg, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j hj =>
    frBK_hi hm (by omega) hw hc h (by have := savedOffs_hi j hj; omega) (savedOffs_lt cfg j hj)
  have rest : ∀ x, x ≠ ptr m + w (cfg.E * a + k) → x ≠ ptr m + w (cfg.E * b + k) →
      (∀ j < cfg.fs, x ≠ frame cfg m + w j) → m'.mem x = mh.mem x := by
    intro x h1 h2' hf
    by_cases hW : InWritable (envBK cfg r0 k0 r1 k1 m mh) (SBK cfg r0 k0 r1 k1) x
    · rcases inW_BK hW with rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd hx h1
      · exact absurd hy h2'
      · exact absurd rfl (hf j hj)
    · exact hso x hW
  have ea := hs a ha k hk
  have eb := hs b hb k hk
  refine ⟨common_frame h hc (fun x hne => ?_) (fun j hj => ?_) h2 h8, ?_⟩
  · by_cases hf : ∃ j < cfg.fs, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hf
      exact .inl ⟨j, hj, rfl, fun hs' => hne (hkept j hs')⟩
    · right
      have hf' : ∀ j < cfg.fs, x ≠ frame cfg m + w j := fun j hj he => hf ⟨j, hj, he⟩
      by_cases h1 : x = ptr m + w (cfg.E * a + k)
      · subst h1; exact in_items h ha hk
      · by_cases h2' : x = ptr m + w (cfg.E * b + k)
        · subst h2'; exact in_items h hb hk
        · exact absurd (rest x h1 h2' hf') hne
  · have hmj := hm.mem 2 j (by omega) (by simpa [envBK, entryEnv, Env.size] using hj)
    have hb2 : (envBK cfg r0 k0 r1 k1 m mh).base 2 = frame cfg m := by simp [envBK, entryEnv, Env.base]
    rw [hb2] at hmj; rw [hmj]; rfl
  · refine slice_xchB_succ hfit hs ha hb hab hk ?_ ?_ ?_
    · rw [← hx, e0, hy, eb]; rfl
    · rw [← hy, e1, hx, ea]; rfl
    · intro e he o ho h1 h2'
      exact rest _ (Rotate.addr_ne hfit he ha ho hk h1) (Rotate.addr_ne hfit he hb ho hk h2')
        fun j hj => items_not_frame h he ho hj

end

/-- The tag byte loop's last byte: the drop's items `xG3` (block `ix` at `blockA.start`, its tag
swapped back), the cache kept. -/
private theorem b48c_end {m mh m' : Machine} {x : Vars} {lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (hr : RegsAre mh (I3.regs m x .b48c)) (hP : I3.P m mh x .b48c) (h13 : x 13 + 1 = 104)
    (hm : Match (envBK cfg 20 (some 10) 11 none m mh) lS m') (hrl : lS.regions.length = 3)
    (hw0 : lS.mem.filter (fun x => x.r == 0) = [⟨0, 0, 1, .init 1 0 1⟩])
    (hw1 : lS.mem.filter (fun x => x.r == 1) = [⟨1, 0, 1, .init 0 0 1⟩])
    (hw : (lS.mem.all fun x => x.r != 2 || decide (x.off + x.n ≤ 424)) = true)
    (hso : SameOutside (InWritable (envBK cfg 20 (some 10) 11 none m mh) (SBK cfg 20 (some 10) 11 none)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ XDrop m m' x (fun _ Chr Gr Ch G => G = xG3 m x Gr ∧ Ch = Chr) := by
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hix := xd_ix hP
  have r10 : mh.reg (Fin.ofNat 32 10) = w (x 13) := regsAre_get hr (by simp [I3.regs])
  have r11 : mh.reg (Fin.ofNat 32 11) = ip m (x 9) + w (x 13) := regsAre_get hr (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hr (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, rfl, h13', rfl⟩ := hP
  have hst := stepBKf (a := xbs m x) (b := x 9) hpre hcom (by omega) (by omega)
    (by omega) h13' hG (by simp only [bkAddr]; rw [r20, r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm hrl hw0 hw1 hw hso h2 h8
  refine ⟨hst.1, G1, Gp, Ch, Gr, Ch, _, hctx, ?_, ?_, hdp, hspl, hmin, rfl, rfl⟩
  · have h1 := hst.2
    rw [h13, show (104 : Nat) = cfg.E from cfgE.symm] at h1
    exact h1.congr fun e _ o ho => xchB_full _ _ _ e o ho
  · exact hC.keep fun e he o ho => by
      rw [cbase_add]
      exact frBK_hi hm (by omega) hw hcom hpre (by omega) (by simp only [cfg_fs, cfgE] at *; omega)

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_0 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hix := xd_ix hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hspl, hmin, rfl, h13, hChr⟩ := hP
  have c1 : mh.reg (Fin.ofNat 32 10) + 1 ≠ mh.reg (Fin.ofNat 32 27) := by
    have := hc _ List.mem_cons_self
    simpa [SBool.eval, Sym.eval, BinOp.eval, I3.env, envBK, entryEnv] using this
  have hx13 : x 13 + 1 ≠ 104 := fun h => c1 (by
    rw [r10, r27, show (1 : Word) = w 1 from rfl, w_add, h])
  have h13' : x 13 < 104 := h13
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  have hst := stepBK (a := xbs m x) (b := x 9) hpre hcom (by omega) (by omega)
    (by omega) h13 hG (by simp only [bkAddr]; rw [r20, r10, ip, add_w_add, cfgE])
    (by simp only [bkAddr]; rw [r11, ip, add_w_add, cfgE]) hm rfl
    (by first | exact .inl rfl | exact .inr rfl) hso h28.1 h28.2
  have hk := frame_keep_items hpre hst.2.2
  have hsl' := slots_keep_frame hk (by simp [ipSlots, ipPull, lvSlots, I3.slots]) hsl
  have kk : ∀ r ∈ [5, 6, 9, 18, 19, 21, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ZesuExec.Fn.Rotate.reg_at hm _
  have k10 : m'.reg (Fin.ofNat 32 10) = w (x 13 + 1) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 10]
    show mh.reg (Fin.ofNat 32 10) + 1 = _
    rw [r10, show (1 : Word) = w 1 from rfl, w_add]
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have k11 : m'.reg (Fin.ofNat 32 11) = mh.reg (Fin.ofNat 32 11) + 1 := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show (Sym.ptr 1 1).eval (envBK cfg 20 (some 10) 11 none m mh) = _
    rfl
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 13 then x 13 + 1 else x j)) (vars16_tail _) hpre he hst.1 hlv hip hsl' ?_ ?_
    · exact ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hst.2.1, cache_fr hk hC, hdp, hspl, hmin,
        rfl, show x 13 + 1 < 104 by omega, hChr⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨(kk 5 (by simp)).trans r5, (kk 6 (by simp)).trans r6, (kk 9 (by simp)).trans r9, k10, ?_,
        (kk 18 (by simp)).trans r18, (kk 19 (by simp)).trans r19, k20.trans r20, (kk 21 (by simp)).trans r21,
        (kk 23 (by simp)).trans r23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, trivial⟩
      show _ = ip m (x 9) + w (x 13 + 1)
      rw [k11, r11, show (1 : Word) = w 1 from rfl, BitVec.add_assoc, w_add]
  · simp only [I3.bud, bF]
    rw [bI0_keep hk, sN_keep hk (o := 192) (by simp [cfg_fs]), sN_keep hk (o := 200) (by simp [cfg_fs]),
      sN_keep hk (o := 208) (by simp [cfg_fs]), sN_keep hk (o := 296) (by simp [cfg_fs]),
      sN_keep hk (o := 344) (by simp [cfg_fs]),
      rN_eq (kk 19 (by simp)), rN_eq (kk 24 (by simp)), rN_n k10 (by omega), q10]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_1 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hP0 := hP
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 10) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at c0
  change (!BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64) = true at c1
  change (mh.reg (Fin.ofNat 32 24) != mh.reg (Fin.ofNat 32 5)) = true at c3
  rw [r10, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at c0
  rw [r5, r19, w_sub (by omega) (by omega), show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c1
  rw [r24, r5, bne_iff_ne, ne_eq] at c3
  have h13 : x 13 + 1 = 104 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13x, -⟩ := hP
    have : x 13 < 104 := h13x
    exact w_inj c0 (by omega) (by omega)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
  have hll : 512 < xll m x := by omega
  have hne3 : x 10 ≠ xla m x + xll m x := fun h => c3 (by rw [h])
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  have q19 : rN 19 mh = xla m x := rN_n r19 (by omega)
  have q24 : rN 24 mh = x 10 := rN_n r24 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  obtain ⟨hcom', hD⟩ := b48c_end hpre hcom hlv hip hr hP0 h13 hm rfl rfl rfl rfl hso h28.1 h28.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, rfl, rfl⟩ := hD
  have hds := drop_start hctx.2.2 hdp hsp hmt
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  have hslk := slotsBK_keep hm (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envBK cfg 20 (some 10) 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have kk : ∀ r ∈ [9, 18, 19, 24, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have s368 : (Sym.init 2 368 8).eval (envBK cfg 20 (some 10) 11 none m mh) = ip m (xb2s m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have k13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm 13]; exact s368
  have e14 : (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval
      (envBK cfg 20 (some 10) 11 none m mh) = ip m (xla m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, pw_mul]
  have e16 : (Sym.bin .add (.var 9) (.bin .mul (.var 5) (.var 27))).eval
      (envBK cfg 20 (some 10) 11 none m mh) = ip m (xla m x + xll m x) := by
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 5 (by decide), v 27 (by decide),
      r9, r5, r27, pw_mul]
  have e17 : (Sym.bin .add (.bin .mul (.var 5) (.var 27)) (.lit 104)).eval
      (envBK cfg 20 (some 10) 11 none m mh) = w (104 * (xla m x + xll m x) + 104) := by
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 5 (by decide), v 27 (by decide), r5, r27]
    rw [w_mul, show (104#64) = w 104 from rfl, w_add, Nat.mul_comm]
  have k14 : m'.reg (Fin.ofNat 32 14) = ip m (xla m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm 14]; exact e14
  have k15 : m'.reg (Fin.ofNat 32 15) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 15]; rfl
  have k16 : m'.reg (Fin.ofNat 32 16) = ip m (xla m x + xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 16]; exact e16
  have k17 : m'.reg (Fin.ofNat 32 17) = w (104 * (xla m x + xll m x) + 104) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 17]; exact e17
  have k22 : m'.reg (Fin.ofNat 32 22) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 22]; rfl
  have k23 : m'.reg (Fin.ofNat 32 23) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 23]; rfl
  have f96 : FrameU64 m' (frame cfg m) 96 (w (104 * (xla m x + xll m x) + 104)) :=
    frBK_val hm (by decide) (sv := .bin .add (.bin .mul (.var 5) (.var 27)) (.lit 104)) rfl (by decide) e17
  have f104 : FrameU64 m' (frame cfg m) 104 (ip m (xla m x)) :=
    frBK_val hm (by decide) (sv := .bin .add (.var 9) (.bin .mul (.var 19) (.var 27))) rfl (by decide) e14
  have f152 : FrameU64 m' (frame cfg m) 152 (w (104 * xla m x)) :=
    frBK_val hm (by decide) (sv := .bin .mul (.var 19) (.var 27)) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 19 (by decide), v 27 (by decide), r19, r27]
          rw [w_mul, Nat.mul_comm])
  have f240 : FrameU64 m' (frame cfg m) 240 (w (xll m x)) :=
    frBK_val hm (by decide) (sv := .bin .sub (.var 5) (.var 19)) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 5 (by decide), v 19 (by decide), r5, r19]
          rw [w_sub (by omega) (by omega)]; congr 1; omega)
  have f376 : FrameU64 m' (frame cfg m) 376 (w (x 10 - (xla m x + xll m x))) :=
    frBK_val hm (by decide) (sv := .bin .sub (.var 24) (.var 5)) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 24 (by decide), v 5 (by decide), r24, r5]
          rw [w_sub (by omega) (by omega)])
  have f304 : FrameU64 m' (frame cfg m) 304 (w (xbs m x - x 10)) :=
    frBK_val hm (by decide) (sv := .var 6) rfl (by decide) (by rw [Sym.eval_var, v 6 (by decide), r6])
  have f352 : FrameU64 m' (frame cfg m) 352 (w (xbs m x)) :=
    frBK_val hm (by decide) (sv := .var 26) rfl (by decide) (by rw [Sym.eval_var, v 26 (by decide), r26])
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .bbe8) :=
    SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]), f96, f104, f152,
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f240, f304, SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]), f352, f376,
      SlotsAre.get hslk (by simp [I3.slots]), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else if j = 13 then 0 else x j)) (vars16_tail _)
      hpre he hcom' hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, Gr, Ch, _, hctx, hG, hC, hdp, hsp, hmt, (show 512 < xll m x from hll), hds.1,
        hds.2.2 hll, show 0 < xll m x by omega, show 0 < (xY m x (xG3 m x Gr)).length by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k13, k14, k15, k16, k17, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, k20.trans r20, k22, k23, (kk 24 (by simp)).trans r24,
        (kk 27 (by simp)).trans r27, trivial⟩
  · have hS := dropS (ph := .b48c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have hS' := dropS (ph := .bbe8) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      s344, t344, q10, rN_eq (kk 24 (by simp)), rN_eq (kk 19 (by simp)), q19, q24, rN_n k22 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_3 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hP0 := hP
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 10) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at c0
  change (!BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64) = true at c1
  change (mh.reg (Fin.ofNat 32 24) == mh.reg (Fin.ofNat 32 5)) = true at c3
  rw [r10, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at c0
  rw [r5, r19, w_sub (by omega) (by omega), show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c1
  rw [r24, r5, beq_iff_eq] at c3
  have h13 : x 13 + 1 = 104 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13x, -⟩ := hP
    have : x 13 < 104 := h13x
    exact w_inj c0 (by omega) (by omega)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
  have hll : 512 < xll m x := by omega
  have he3 : x 10 = xla m x + xll m x := w_inj c3 (by omega) (by omega)
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  have q19 : rN 19 mh = xla m x := rN_n r19 (by omega)
  have q24 : rN 24 mh = x 10 := rN_n r24 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  obtain ⟨hcom', hD⟩ := b48c_end hpre hcom hlv hip hr hP0 h13 hm rfl rfl rfl rfl hso h28.1 h28.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, rfl, rfl⟩ := hD
  have hds := drop_start hctx.2.2 hdp hsp hmt
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  have hslk := slotsBK_keep hm (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envBK cfg 20 (some 10) 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have kk : ∀ r ∈ [9, 18, 21, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have s368 : (Sym.init 2 368 8).eval (envBK cfg 20 (some 10) 11 none m mh) = ip m (xb2s m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have s296 : (Sym.init 2 296 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xK m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [ipSlots]))
  have s320 : (Sym.init 2 320 8).eval (envBK cfg 20 (some 10) 11 none m mh) = w (xbs m x + xK m x) :=
    init_frame (fun _ => rfl) (SlotsAre.get hsl (by simp [I3.slots]))
  have k10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 10]; rfl
  have k11 : m'.reg (Fin.ofNat 32 11) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 11]
    show mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19) = _
    rw [r5, r19, w_sub (by omega) (by omega)]; congr 1; omega
  have k12 : m'.reg (Fin.ofNat 32 12) = ip m (xla m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 9) + mh.reg (Fin.ofNat 32 19) * mh.reg (Fin.ofNat 32 27) + 0#64 * mh.reg (Fin.ofNat 32 27) = _
    rw [r9, r19, r27, BitVec.zero_mul, BitVec.add_zero, pw_mul]
  have k13 : m'.reg (Fin.ofNat 32 13) = ip m (xb2s m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]
    show (Sym.init 2 368 8).eval (envBK cfg 20 (some 10) 11 none m mh) + 0#64 * mh.reg (Fin.ofNat 32 27) = _
    rw [s368, BitVec.zero_mul, BitVec.add_zero]
  have k14 : m'.reg (Fin.ofNat 32 14) = w (104 * xla m x + 104) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 14]
    show 0#64 * mh.reg (Fin.ofNat 32 27) + mh.reg (Fin.ofNat 32 19) * mh.reg (Fin.ofNat 32 27) + 104#64 = _
    rw [r19, r27, BitVec.zero_mul, BitVec.zero_add, w_mul, show (104#64) = w 104 from rfl, w_add, Nat.mul_comm]
  have k23 : m'.reg (Fin.ofNat 32 23) = w (xK m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm 23]; exact s296
  have k29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by rw [ZesuExec.Fn.Rotate.reg_at hm 29]; exact s320
  have f304 : FrameU64 m' (frame cfg m) 304 (w (xbs m x - x 10)) :=
    frBK_val hm (by decide) (sv := .var 6) rfl (by decide) (by rw [Sym.eval_var, v 6 (by decide), r6])
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .be50) :=
    SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f304, SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else if j = 13 then 0 else if j = 14 then 0 else x j))
      (vars16_tail _) hpre he hcom' hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, Gr, Ch, _, hctx, hG, hC, hdp, hsp, hmt, (show 512 < xll m x from hll), _, hds.1,
        hds.2.2 hll, (show 0 = (xY m x (xG3 m x Gr)).length by omega), (show 0 < xll m x - 0 by omega),
        (bswapG_zero _ _ _).symm⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k10, k11, k12, k13, k14, (kk 18 (by simp)).trans r18,
        k20.trans r20, (kk 21 (by simp)).trans r21, k23, (kk 24 (by simp)).trans r24,
        (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26, (kk 27 (by simp)).trans r27, k29, trivial⟩
  · have hS := dropS (ph := .b48c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have hS' := dropS (ph := .be50) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      s344, t344, q10, rN_eq (kk 24 (by simp)), q19, q24, rN_n k11 (by omega), rN_n k10 (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_6 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[6]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hP0 := hP
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval] at c0 c1 c2
  change (mh.reg (Fin.ofNat 32 10) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at c0
  change BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64 = true at c1
  change (mh.reg (Fin.ofNat 32 24) == mh.reg (Fin.ofNat 32 5)) = true at c2
  rw [r10, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at c0
  rw [r5, r19, w_sub (by omega) (by omega), show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c1
  rw [r24, r5, beq_iff_eq] at c2
  have h13 : x 13 + 1 = 104 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13x, -⟩ := hP
    have : x 13 < 104 := h13x
    exact w_inj c0 (by omega) (by omega)
  simp only [decide_eq_true_eq] at c1
  have hll : xll m x ≤ 512 := by omega
  have he2 : x 10 = xla m x + xll m x := w_inj c2 (by omega) (by omega)
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  obtain ⟨hcom', hD⟩ := b48c_end hpre hcom hlv hip hr hP0 h13 hm rfl rfl rfl rfl hso h28.1 h28.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, rfl, rfl⟩ := hD
  have hds := drop_start hctx.2.2 hdp hsp hmt
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  have hslk := slotsBK_keep hm (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envBK cfg 20 (some 10) 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have kk : ∀ r ∈ [9, 18, 19, 21, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have k10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 10]; rfl
  have k12 : m'.reg (Fin.ofNat 32 12) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19) = _
    rw [r5, r19, w_sub (by omega) (by omega)]; congr 1; omega
  have f304 : FrameU64 m' (frame cfg m) 304 (w (xbs m x - x 10)) :=
    frBK_val hm (by decide) (sv := .var 6) rfl (by decide) (by rw [Sym.eval_var, v 6 (by decide), r6])
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .b92c) :=
    SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f304, SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else if j = 13 then 0 else x j)) (vars16_tail _)
      hpre he hcom' hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, Gr, Ch, _, hctx, hG, hC, hdp, hsp, hmt, (show xll m x ≤ 512 from hll), hds.1,
        hds.2.1 hll, .inr (show 0 = (xY m x (xG3 m x Gr)).length by omega)⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k10, k12, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, k20.trans r20, (kk 21 (by simp)).trans r21, (kk 23 (by simp)).trans r23,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26,
        (kk 27 (by simp)).trans r27, trivial⟩
  · have hS := dropS (ph := .b48c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have hS' := dropS (ph := .b92c) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      s344, t344, q10, rN_eq (kk 24 (by simp))]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_7 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[7]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hP0 := hP
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 10) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at c0
  change BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64 = true at c1
  change (mh.reg (Fin.ofNat 32 5) == mh.reg (Fin.ofNat 32 19)) = true at c3
  rw [r10, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at c0
  rw [r5, r19, w_sub (by omega) (by omega), show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c1
  rw [r5, r19, beq_iff_eq] at c3
  have h13 : x 13 + 1 = 104 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13x, -⟩ := hP
    have : x 13 < 104 := h13x
    exact w_inj c0 (by omega) (by omega)
  simp only [decide_eq_true_eq] at c1
  have hll : xll m x ≤ 512 := by omega
  have he3 : xla m x + xll m x = xla m x := w_inj c3 (by omega) (by omega)
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  obtain ⟨hcom', hD⟩ := b48c_end hpre hcom hlv hip hr hP0 h13 hm rfl rfl rfl rfl hso h28.1 h28.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, rfl, rfl⟩ := hD
  have hds := drop_start hctx.2.2 hdp hsp hmt
  have hslk := slotsBK_keep hm (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envBK cfg 20 (some 10) 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have kk : ∀ r ∈ [9, 18, 19, 21, 23, 24, 25, 26, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have k10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 10]; rfl
  have k12 : m'.reg (Fin.ofNat 32 12) = w (xll m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 12]
    show mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19) = _
    rw [r5, r19, w_sub (by omega) (by omega)]; congr 1; omega
  have f304 : FrameU64 m' (frame cfg m) 304 (w (xbs m x - x 10)) :=
    frBK_val hm (by decide) (sv := .var 6) rfl (by decide) (by rw [Sym.eval_var, v 6 (by decide), r6])
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .b92c) :=
    SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f304, SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else if j = 13 then 0 else x j)) (vars16_tail _)
      hpre he hcom' hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, Gr, Ch, _, hctx, hG, hC, hdp, hsp, hmt, (show xll m x ≤ 512 from hll), hds.1,
        hds.2.1 hll, .inl (show 0 = xll m x by omega)⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 9 (by simp)).trans r9, k10, k12, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, k20.trans r20, (kk 21 (by simp)).trans r21, (kk 23 (by simp)).trans r23,
        (kk 24 (by simp)).trans r24, (kk 25 (by simp)).trans r25, (kk 26 (by simp)).trans r26,
        (kk 27 (by simp)).trans r27, trivial⟩
  · have hS := dropS (ph := .b48c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have hS' := dropS (ph := .b92c) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      s344, t344, q10, rN_eq (kk 24 (by simp))]
    omega

set_option maxHeartbeats 400000 in
theorem B10553.leaf_45bc_8 : LeafGoal B10553.plan B10553.plan.cuts[400]! (B10553.plan.leaves addr% B10553 + 0x45bc)[8]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  have hP0 := hP
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hr' := hr
  simp only [I3.regs, RegsAre] at hr'
  obtain ⟨r5, r6, r9, r10, r11, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := hr'
  have c0 := hc _ List.mem_cons_self
  have c1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_lit, Sym.eval_bin, Sym.eval_var, BinOp.eval] at c0 c1 c2 c3
  change (mh.reg (Fin.ofNat 32 10) + 1#64 == mh.reg (Fin.ofNat 32 27)) = true at c0
  change BitVec.ult (mh.reg (Fin.ofNat 32 5) - mh.reg (Fin.ofNat 32 19)) 513#64 = true at c1
  change (mh.reg (Fin.ofNat 32 24) != mh.reg (Fin.ofNat 32 5)) = true at c2
  change (mh.reg (Fin.ofNat 32 5) != mh.reg (Fin.ofNat 32 19)) = true at c3
  rw [r10, r27, show w (x 13) + 1#64 = w (x 13 + 1) from w_add _ _, beq_iff_eq] at c0
  rw [r5, r19, w_sub (by omega) (by omega), show (513#64) = w 513 from rfl, w_ult (by omega) (by omega)] at c1
  rw [r24, r5, bne_iff_ne, ne_eq] at c2
  rw [r5, r19, bne_iff_ne, ne_eq] at c3
  have h13 : x 13 + 1 = 104 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h13x, -⟩ := hP
    have : x 13 < 104 := h13x
    exact w_inj c0 (by omega) (by omega)
  simp only [decide_eq_true_eq] at c1
  have hll : xll m x ≤ 512 := by omega
  have hne2 : x 10 ≠ xla m x + xll m x := fun h => c2 (by rw [h])
  have hne3 : xll m x ≠ 0 := fun h => c3 (by rw [h, Nat.add_zero])
  have q10 : rN 10 mh = x 13 := rN_n r10 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only
    simp only [I3.bud, bF]
    rw [q10]
    omega
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envBK cfg 20 (some 10) 11 none m mh) _ m' := hm'
  have h28 := sp_s0_kept hcom hm (fr := 2) (by simp [envBK, entryEnv, Env.base]) rfl rfl
  obtain ⟨hcom', hD⟩ := b48c_end hpre hcom hlv hip hr hP0 h13 hm rfl rfl rfl rfl hso h28.1 h28.2
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, rfl, rfl⟩ := hD
  have hds := drop_start hctx.2.2 hdp hsp hmt
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  have hslk := slotsBK_keep hm (by decide) (by rfl) hsl
  have v : ∀ i < 32, (envBK cfg 20 (some 10) 11 none m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ _ => rfl
  have kk : ∀ r ∈ [5, 9, 18, 19, 24, 27],
      m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ZesuExec.Fn.Rotate.reg_at hm _
  have k20 : m'.reg (Fin.ofNat 32 20) = mh.reg (Fin.ofNat 32 20) :=
    (ZesuExec.Fn.Rotate.reg_at hm 20).trans (bkReg_eval mh _ 0 20 (some 10) rfl)
  have k11 : m'.reg (Fin.ofNat 32 11) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 11]; rfl
  have k13 : m'.reg (Fin.ofNat 32 13) = neg (x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm 13]
    show (0 : Word) - mh.reg (Fin.ofNat 32 24) = _
    have h10 : x 10 < 2 ^ 64 := by omega
    rw [r24]; apply BitVec.eq_of_toNat_eq; simp only [neg, w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h10, show (0 : Word).toNat = 0 from rfl]; omega
  have f240 : FrameU64 m' (frame cfg m) 240 (w (xll m x)) :=
    frBK_val hm (by decide) (sv := .bin .sub (.var 5) (.var 19)) rfl (by decide)
      (by simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 5 (by decide), v 19 (by decide), r5, r19]
          rw [w_sub (by omega) (by omega)]; congr 1; omega)
  have f304 : FrameU64 m' (frame cfg m) 304 (w (xbs m x - x 10)) :=
    frBK_val hm (by decide) (sv := .var 6) rfl (by decide) (by rw [Sym.eval_var, v 6 (by decide), r6])
  have f352 : FrameU64 m' (frame cfg m) 352 (w (xbs m x)) :=
    frBK_val hm (by decide) (sv := .var 26) rfl (by decide) (by rw [Sym.eval_var, v 26 (by decide), r26])
  have f392 : FrameU64 m' (frame cfg m) 392 (neg (x 10)) :=
    frBK_val hm (by decide) (sv := .bin .sub (.lit 0) (.var 24)) rfl (by decide)
      ((ZesuExec.Fn.Rotate.reg_at hm 13).symm.trans k13)
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m x .b4fc) :=
    SlotsAre.append (SlotsAre.left hslk) ⟨SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f240, f304, SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), SlotsAre.get hslk (by simp [I3.slots]),
      SlotsAre.get hslk (by simp [I3.slots]), f352, f392, SlotsAre.get hslk (by simp [I3.slots]), trivial⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (vars16 (fun j => if j = 12 then 0 else if j = 13 then 0 else x j)) (vars16_tail _)
      hpre he hcom' hlv hip hsl2 ?_ ?_
    · exact ⟨G1, Gp, Ch, Gr, Ch, _, hctx, hG, hC, hdp, hsp, hmt, (show xll m x ≤ 512 from hll), hds.1, hds.2.1 hll,
        show 0 < xll m x by omega, show 0 < (xY m x (xG3 m x Gr)).length by omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨(kk 5 (by simp)).trans r5, (kk 9 (by simp)).trans r9, k11, k13, (kk 18 (by simp)).trans r18,
        (kk 19 (by simp)).trans r19, k20.trans r20, (kk 24 (by simp)).trans r24, (kk 27 (by simp)).trans r27,
        trivial⟩
  · have hS := dropS (ph := .b48c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have hS' := dropS (ph := .b4fc) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have t344 := sN_w hsl2 (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      s344, t344, q10, rN_eq (kk 19 (by simp)), rN_eq (kk 24 (by simp))]
    omega

theorem B10553.leaf_4ae8_0 : LeafGoal B10553.plan B10553.plan.cuts[427]! (B10553.plan.leaves addr% B10553 + 0x4ae8)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hS := dropS (ph := .b9b8) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x - x 10) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_var, v 26 (by decide), v 24 (by decide), r26, r24, beq_iff_eq] at c1
  have he0 : xbs m x = x 10 := w_inj c1 (by omega) (by omega)
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, hCp, hK⟩ := hP
  have q19 := rN_n r19 (by omega)
  have q22 := rN_n r22 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hD : XDrop m m' x (fun Gp Chr Gr Ch G => ∃ G5, Copied m x Gp Gr G5 Ch ∧
      G = bswapG G5 (x 10) (xbs m x + xK m x - (xbs m x - x 10)) (xbs m x - x 10)) :=
    ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2, cache_keepF' hm' (by decide) (by decide) hcom hpre hC,
      hdp, hsp, hmt, G, hCp, by rw [show xbs m x - x 10 = 0 by omega, bswapG_zero]⟩
  obtain ⟨G1', Gp', Ch', G', hctx', hG', hC', hI', hbb', hla', hbs', hll'⟩ := xdrop_roll hD
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; show (Sym.init 0 320 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots])
  have k19 := keep_r hm' (by decide) rfl (v 19 (by decide)) r19
  have k22 := keep_r hm' (by decide) rfl (v 22 (by decide)) r22
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++
      I3.slots m (upd (upd (upd x 4 (xbs m x - x 10)) 5 (xbs m x - x 10)) 9 (x 9 + 1)) .b2b4) :=
    slots_tail hsl' (N := []) trivial (by simp [I3.slots, upd] <;> exact ⟨rfl, rfl⟩)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd (upd (upd x 4 (xbs m x - x 10)) 5 (xbs m x - x 10)) 9 (x 9 + 1))
      (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1', Gp', Ch', G', hctx', hG', hC', hI', hbb', Nat.succ_pos _, rfl⟩
    · simp only [I3.regs, RegsAre]
      refine ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, keep_r hm' (by decide) rfl (v 18 (by decide)) r18,
        ?_, k22, keep_r hm' (by decide) rfl (v 23 (by decide)) r23, keep_r hm' (by decide) rfl (v 25 (by decide)) r25,
        keep_r hm' (by decide) rfl (v 27 (by decide)) r27, ?_, trivial⟩
      · rw [k19]; show w (xbs m x) = w ((xP m x).la (xbs m x - x 10) (x 6) (x 9 + 1) + (xbs m x - x 10))
        rw [hla']; congr 1; omega
      · rw [g29]; show w (xbs m x + xK m x) = w ((xP m x).bs (xbs m x - x 10) (x 6) (x 9 + 1))
        rw [hbs']
  · have hS' := dropS (x := upd (upd (upd x 4 (xbs m x - x 10)) 5 (xbs m x - x 10)) 9 (x 9 + 1)) (ph := .b2b4)
      hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    simp (config := {decide := true}) only [upd, Nat.reduceEqDiff, ↓reduceIte, Nat.reduceLTLE] at hS'
    have p19 := rN_n k19 (by omega)
    have p22 := rN_n k22 (by omega)
    have p29 := rN_n g29 (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q19, p19, q22, p22, p29, w_toNat (show xK m x < 2 ^ 64 by omega)]
    omega

theorem B10553.leaf_4ae8_1 : LeafGoal B10553.plan B10553.plan.cuts[427]! (B10553.plan.leaves addr% B10553 + 0x4ae8)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
  have hS := dropS (ph := .b9b8) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = w (xbs m x - x 10) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  have c1 := hc _ List.mem_cons_self
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_var, v 26 (by decide), v 24 (by decide), r26, r24, bne_iff_ne, ne_eq] at c1
  have hlt : x 10 < xbs m x := by
    rcases Nat.lt_or_ge (x 10) (xbs m x) with h | h
    · exact h
    · exact absurd (by rw [show xbs m x = x 10 by omega]) c1
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, hCp, hK⟩ := hP
  have q19 := rN_n r19 (by omega)
  have q22 := rN_n r22 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hsl2 : SlotsAre m' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bb50) :=
    slots_tail hsl' (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  have s320 : (Sym.init 0 320 8).eval (envF cfg m mh) = w (xbs m x + xK m x) := slot_init hsl (by simp [I3.slots])
  have g10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; rfl
  have g11 : m'.reg (Fin.ofNat 32 11) = ip m (x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 24) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 24 (by decide), v 27 (by decide),
      r9, r24, r27, pw_mul]
  have g12 : m'.reg (Fin.ofNat 32 12) = ip m (xbs m x + xK m x - (xbs m x - x 10)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .add (.var 9) (.bin .mul (.bin .sub (.init 0 320 8) (.var 22)) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 22 (by decide), v 27 (by decide),
      r9, r22, r27, s320]
    rw [w_sub (by omega) (by omega), pw_mul]
  have g29 : m'.reg (Fin.ofNat 32 29) = w (xbs m x + xK m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 29]; exact s320
  exit_intro
  all_goals dsimp only
  · exact he
  · refine i3F_of (upd x 12 0) (upd_tail (by decide)) hpre he hst.1 hlv hip hsl2 ?_ ?_
    · simp only [I3.P]
      exact ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG.keep hst.2,
        cache_keepF' hm' (by decide) (by decide) hcom hpre hC, hdp, hsp, hmt, G, hCp,
        (bswapG_zero G _ _).symm, by show 0 < xbs m x - x 10; omega⟩
    · simp only [I3.regs, RegsAre]
      exact ⟨keep_r hm' (by decide) rfl (v 9 (by decide)) r9, g10, g11, g12,
        keep_r hm' (by decide) rfl (v 18 (by decide)) r18, keep_r hm' (by decide) rfl (v 19 (by decide)) r19,
        keep_r hm' (by decide) rfl (v 22 (by decide)) r22, keep_r hm' (by decide) rfl (v 23 (by decide)) r23,
        keep_r hm' (by decide) rfl (v 25 (by decide)) r25, keep_r hm' (by decide) rfl (v 27 (by decide)) r27,
        g29, trivial⟩
  · have hS' := dropS (ph := .bb50) hsl2 (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have p19 := rN_n (keep_r hm' (by decide) rfl (v 19 (by decide)) r19) (by omega)
    have p22 := rN_n (keep_r hm' (by decide) rfl (v 22 (by decide)) r22) (by omega)
    have p10 := rN_n g10 (by omega)
    simp only [I3.bud, bF]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q19, p19, q22, p22, p10]
    omega

theorem B10553.leaf_4684_0 : LeafGoal B10553.plan B10553.plan.cuts[403]! (B10553.plan.leaves addr% B10553 + 0x4684)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b554) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = cp m (x 12) := regsAre_get hR (by simp [I3.regs])
  have r22 : mh.reg (Fin.ofNat 32 22) = ip m (xla m x + x 12 + x 13 + x 14) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = neg (x 14) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, hM, hX, h4, h5, h10r⟩ := hP
  have hY := h5
  rw [length_rowsAt] at hY
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_eq h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  clear hc
  have q25 := tN_of r25 (by omega)
  have q24 := rN_n r24 (by omega)
  have q19 := rN_n r19 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have k9 := keep_r hm' (by decide) rfl (v 9 (by decide)) r9
  have k18 := keep_r hm' (by decide) rfl (v 18 (by decide)) r18
  have k19 := keep_r hm' (by decide) rfl (v 19 (by decide)) r19
  have k20 := keep_r hm' (by decide) rfl (v 20 (by decide)) r20
  have k24 := keep_r hm' (by decide) rfl (v 24 (by decide)) r24
  have k25 := keep_r hm' (by decide) rfl (v 25 (by decide)) r25
  have k27 := keep_r hm' (by decide) rfl (v 27 (by decide)) r27
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x46c4 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hE0 : xla m x + x 12 + (x 13 + x 14) < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + x 12 + (x 13 + x 14))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]; simp only [ip, Nat.add_assoc]
  have g11 : m'.reg 11 = frame cfg m + w (424 + cfg.E * x 12) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 21).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 21 (by decide), r21]; show cbase m + w (104 * x 12) = _; rw [cbase_add, cfgE]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack hpre
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have hdj := hpre.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have hai' : 424 + cfg.E * x 12 + 104 ≤ cfg.fs := by simp only [cfgE, cfg_fs]; omega
  have t1 : (m'.reg 11).toNat = (frame cfg m).toNat + 424 + 104 * x 12 := by
    rw [g11, frame_addr hpre (by omega), cfgE]; omega
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (xla m x + x 12 + (x 13 + x 14)) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this
    simp only [cfg_fs, cfg_stack, cfgE] at *; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [w, BitVec.toNat_ofNat]
      simp only [cfg_fs, cfg_stack, cfgE] at *; unfold Layout.ramLo Layout.ramHi at *; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add,
        frame_eq_low hpre (by omega)]
      exact hst.1.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hG' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  all_goals have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hSl : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = xla m x + x 12 + (x 13 + x 14) then Ch (x 12) o else G e o) := by
      refine cpy_elem hpre hpost hG' hE0 g10 g12 hne
        (by rw [t1]; simp only [cfg_fs] at *; unfold Layout.ramHi at hhi; omega) fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact stack_not_scratch hpre (frame_in_stack hpre (by omega))
      · rw [g11, add_w_add, show 424 + cfg.E * x 12 + o = 424 + (cfg.E * x 12 + o) by omega, ← cbase_add]
        exact hC' (x 12) (by omega) o (by rw [cfgE]; exact ho)
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hlt' : ltBy cfg.key (row cfg.E G (xla m x + xll m x + (x 13 + x 14))) (row cfg.E Ch (x 12)) = false := by
      rw [← Nat.add_assoc]; exact hlt
    have hstep := mergeAtX_takeX (Gm' := fun e o => if e = xla m x + x 12 + (x 13 + x 14) then
        Ch (x 12) o else G e o) hM hX h4 h5 (Nat.le_trans hb.2.2.2.2.1 hb.2.2.1) hlt' (fun z => by
      by_cases hz : z = xla m x + x 12 + (x 13 + x 14) <;> simp [row, hz])
    have hR'' : RegsAre m'' (I3.regs m x .b594) := by
      simp only [I3.regs, RegsAre]
      exact ⟨(hk _).trans k9, (hk _).trans k18, (hk _).trans k19, (hk _).trans k20, (hk _).trans k24,
        (hk _).trans k25, (hk _).trans k27, trivial⟩
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ ?_ hlv hip hS''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hSl, hC'.keep hkC2, hdp, hsp, hmt, h1, hstep.1, hstep.2, h5⟩ hR''
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
  · have hS' := dropS (ph := .b594) hS'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hS'' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_n ((hk _).trans k24) (by omega)
    have p19 := rN_n ((hk _).trans k19) (by omega)
    have p25 := tN_of ((hk _).trans k25) (by omega)
    simp only [I3.bud, bF, Callee.memcpy]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q25, p25]
    omega

theorem B10553.leaf_4684_1 : LeafGoal B10553.plan B10553.plan.cuts[403]! (B10553.plan.leaves addr% B10553 + 0x4684)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b554) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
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
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, hM, hX, h4, h5, h10r⟩ := hP
  have hY := h5
  rw [length_rowsAt] at hY
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_ne h10r (by simpa [I3.env, SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  clear hc
  have q25 := tN_of r25 (by omega)
  have q24 := rN_n r24 (by omega)
  have q19 := rN_n r19 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hkC := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hG' := hG.keep hst.2
  have hC' := hC.keep hkC
  have k9 := keep_r hm' (by decide) rfl (v 9 (by decide)) r9
  have k18 := keep_r hm' (by decide) rfl (v 18 (by decide)) r18
  have k19 := keep_r hm' (by decide) rfl (v 19 (by decide)) r19
  have k20 := keep_r hm' (by decide) rfl (v 20 (by decide)) r20
  have k21 := keep_r hm' (by decide) rfl (v 21 (by decide)) r21
  have k22 := keep_r hm' (by decide) rfl (v 22 (by decide)) r22
  have k23 := keep_r hm' (by decide) rfl (v 23 (by decide)) r23
  have k24 := keep_r hm' (by decide) rfl (v 24 (by decide)) r24
  have k25 := keep_r hm' (by decide) rfl (v 25 (by decide)) r25
  have k26 := keep_r hm' (by decide) rfl (v 26 (by decide)) r26
  have k27 := keep_r hm' (by decide) rfl (v 27 (by decide)) r27
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x46a0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have hE0 : xla m x + x 12 + (x 13 + x 14) < len m := by omega
  have hE1 : xla m x + xll m x + (x 13 + x 14) < len m := by omega
  have g10 : m'.reg 10 = ptr m + w (cfg.E * (xla m x + x 12 + (x 13 + x 14))) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.var 22).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 22 (by decide), r22, cfgE]; simp only [ip, Nat.add_assoc]
  have g11 : m'.reg 11 = ptr m + w (cfg.E * (xla m x + xll m x + (x 13 + x 14))) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 23).eval (envF cfg m mh) = _
    rw [Sym.eval_var, v 23 (by decide), r23, cfgE]; simp only [ip, Nat.add_assoc]
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]; rfl
  have hfit := pre_hfit hpre
  have hram := pre_ram hpre
  have t1 : (m'.reg 11).toNat = (ptr m).toNat + 104 * (xla m x + xll m x + (x 13 + x 14)) := by
    rw [g11]; have := field_toNat hpre hE1 (j := 0) (by decide); simpa [cfgE] using this
  have t0 : (m'.reg 10).toNat = (ptr m).toNat + 104 * (xla m x + x 12 + (x 13 + x 14)) := by
    rw [g10]; have := field_toNat hpre hE0 (j := 0) (by decide); simpa [cfgE] using this
  have hne : m'.reg 10 ≠ m'.reg 11 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [t0, t1] at this; omega
  have h104 : 104 * (xla m x + xll m x + (x 13 + x 14)) + 104 ≤ 104 * len m := by
    have := Nat.mul_le_mul_left 104 hE1; omega
  have hdI := dst_item hpre hE0 g10 g12
  exit_intro
  all_goals dsimp only
  · exact he
  · refine cpy_pre (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hst.1.2.2.2.2.2.2 fun _ => ⟨?_, ?_, ?_, ?_⟩
    · rw [t1, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g11, add_w_add]
      exact slice_some hG' (by simp only [cfgE]; omega)
    · have := Nat.mul_le_mul_left 104 hE0
      rw [t0, g12]; simp only [cfgE] at hram; simp only [w, BitVec.toNat_ofNat]; omega
    · intro i hi; rw [g12] at hi; simp only [w, BitVec.toNat_ofNat] at hi; rw [g10, add_w_add]
      have := Nat.mul_le_mul_left 104 hE0
      exact slice_some hG' (by simp only [cfgE]; omega)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hk : ∀ r, m''.reg r = m'.reg r := memcpy_reg hpost
  all_goals have hS'' := slots_cpy (lo := cfg.fs) hpre hpost (fun x hx => .inl (hdI x hx)) hsl' rfl (Nat.le_refl _)
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hSl : SliceIs cfg.E (len m) (ptr m) m''
        (fun e o => if e = xla m x + x 12 + (x 13 + x 14) then G (xla m x + xll m x + (x 13 + x 14)) o
          else G e o) := by
      refine cpy_elem hpre hpost hG' hE0 g10 g12 hne (by rw [t1]; simp only [cfgE] at hfit; omega)
        fun o ho => ⟨?_, ?_⟩
      · rw [g11, add_w_add]
        exact items_not_scratch hpre (in_items hpre hE1 (by rw [cfgE]; exact ho))
      · rw [g11, add_w_add]; exact hG' _ hE1 o (by rw [cfgE]; exact ho)
    have hkC2 : ∀ e < 512, ∀ o < cfg.E,
        m''.mem (cbase m + w (cfg.E * e + o)) = m'.mem (cbase m + w (cfg.E * e + o)) := fun e he o ho => by
      rw [cbase_add]
      have hst' := frame_in_stack hpre (show 424 + (cfg.E * e + o) < cfg.fs by simp only [cfg_fs, cfgE] at *; omega)
      exact cpy_keep hpre hpost (.inr hst') fun hx => items_not_stack hpre (hdI _ hx) hst'
    have hlt' : ltBy cfg.key (row cfg.E G (xla m x + xll m x + (x 13 + x 14))) (row cfg.E Ch (x 12)) = true := by
      rw [← Nat.add_assoc]; exact hlt
    have hstep := mergeAtX_takeY (Gm' := fun e o => if e = xla m x + x 12 + (x 13 + x 14) then
        G (xla m x + xll m x + (x 13 + x 14)) o else G e o) hM hX h4 h5 (Nat.le_trans hb.2.2.2.2.1 hb.2.2.1)
      hlt' (fun z => by by_cases hz : z = xla m x + x 12 + (x 13 + x 14) <;> simp [row, hz])
    have hR'' : RegsAre m'' (I3.regs m x .b570) := by
      simp only [I3.regs, RegsAre]
      exact ⟨(hk _).trans k9, (hk _).trans k18, (hk _).trans k19, (hk _).trans k20, (hk _).trans k21,
        (hk _).trans k22, (hk _).trans k23, (hk _).trans k24, (hk _).trans k25, (hk _).trans k26,
        (hk _).trans k27, trivial⟩
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ ?_ hlv hip hS''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hSl, hC'.keep hkC2, hdp, hsp, hmt, h1, hstep.1, hstep.2, h4⟩ hR''
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · exact common_cpy hpre hst.1 hpost fun x hx => .inl (hdI x hx)
  · have hS' := dropS (ph := .b570) hS'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hS'' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_n ((hk _).trans k24) (by omega)
    have p19 := rN_n ((hk _).trans k19) (by omega)
    have p25 := tN_of ((hk _).trans k25) (by omega)
    simp only [I3.bud, bF, memmoveC, Memmove.bound]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, q19, p19, s344, t344, q25, p25]
    omega

theorem B10553.leaf_4a5c_0 : LeafGoal B10553.plan B10553.plan.cuts[424]! (B10553.plan.leaves addr% B10553 + 0x4a5c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hS := dropS (ph := .b92c) hsl (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
  have s344 := sN_w hsl (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have r9 : mh.reg (Fin.ofNat 32 9) = ptr m + w 0 := regsAre_get hR (by simp [I3.regs])
  have r10 : mh.reg (Fin.ofNat 32 10) = w (x 12) := regsAre_get hR (by simp [I3.regs])
  have r12 : mh.reg (Fin.ofNat 32 12) = w (xll m x) := regsAre_get hR (by simp [I3.regs])
  have r18 : mh.reg (Fin.ofNat 32 18) = w (2 ^ 64 - 104) := regsAre_get hR (by simp [I3.regs])
  have r19 : mh.reg (Fin.ofNat 32 19) = w (xla m x + x 12 + x 13) := regsAre_get hR (by simp [I3.regs])
  have r20 : mh.reg (Fin.ofNat 32 20) = ip m (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r21 : mh.reg (Fin.ofNat 32 21) = w (xK m x - 1) := regsAre_get hR (by simp [I3.regs])
  have r23 : mh.reg (Fin.ofNat 32 23) = w (xK m x) := regsAre_get hR (by simp [I3.regs])
  have r24 : mh.reg (Fin.ofNat 32 24) = w (x 10) := regsAre_get hR (by simp [I3.regs])
  have r25 : mh.reg (Fin.ofNat 32 25) = pm m := regsAre_get hR (by simp [I3.regs])
  have r26 : mh.reg (Fin.ofNat 32 26) = w (xbs m x) := regsAre_get hR (by simp [I3.regs])
  have r27 : mh.reg (Fin.ofNat 32 27) = w 104 := regsAre_get hR (by simp [I3.regs])
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, h1, hM, hX, hend⟩ := hP
  have hai := hM.2.1
  have hbi := hM.2.2.1
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  have hbl : (xP m x).b2e ≤ xla m x := Nat.le_trans hb.2.2.2.2.1 hb.2.2.1
  have q24 := rN_n r24 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hG' := hG.keep hst.2
  have hC' := hC.keep (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512))
  have k9 := keep_r hm' (by decide) rfl (v 9 (by decide)) r9
  have k18 := keep_r hm' (by decide) rfl (v 18 (by decide)) r18
  have k20 := keep_r hm' (by decide) rfl (v 20 (by decide)) r20
  have k21 := keep_r hm' (by decide) rfl (v 21 (by decide)) r21
  have k23 := keep_r hm' (by decide) rfl (v 23 (by decide)) r23
  have k24 := keep_r hm' (by decide) rfl (v 24 (by decide)) r24
  have k25 := keep_r hm' (by decide) rfl (v 25 (by decide)) r25
  have k26 := keep_r hm' (by decide) rfl (v 26 (by decide)) r26
  have k27 := keep_r hm' (by decide) rfl (v 27 (by decide)) r27
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x4a88 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (xla m x + x 12 + x 13) := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.bin .add (.var 9) (.bin .mul (.var 19) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 19 (by decide), v 27 (by decide),
      r9, r19, r27, pw_mul]
  have g11 : m'.reg 11 = cp m (x 12) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.bin .add (.ptr 0 424) (.bin .mul (.var 10) (.var 27))).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_ptr, BinOp.eval, v 10 (by decide), v 27 (by decide), r10, r27]
    rw [show (envF cfg m mh).base 0 = frame cfg m by simp [envF, entryEnv, Env.base],
      show BitVec.ofInt 64 424 = w 424 from rfl, w_mul, Nat.mul_comm, cp, cbase_add, BitVec.add_assoc, w_add]
  have g12 : m'.reg 12 = w (104 * (xll m x - x 12)) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.bin .mul (.bin .sub (.var 12) (.var 10)) (.var 27)).eval _ = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 12 (by decide), v 10 (by decide), v 27 (by decide),
      r12, r10, r27]
    rw [w_sub (by omega) (by omega), w_mul, Nat.mul_comm]
  have hdn : xla m x + x 12 + x 13 + (xll m x - x 12) ≤ len m := by omega
  have hsn : x 12 + (xll m x - x 12) ≤ 512 := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hG' hC' false g10 g11 g12 hdn hsn
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hq := cpyCI hpre hst.1 hpost hG' hC' g10 g11 g12 hdn hsn
  all_goals have hS'' := cpyCI_slots hpre hpost g10 g12 hdn rfl hsl'
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hMg : Merged m x Gp Gr (cpyG G Ch (xla m x + x 12 + x 13) (x 12) (xll m x - x 12)) := by
      rw [merged_iff]
      rcases hend with h | h
      · have hM' := hM
        rw [h] at hM'
        have e0 : cpyG G Ch (xla m x + x 12 + x 13) (x 12) (xll m x - x 12) = G := by
          funext e o; simp only [cpyG]; rw [if_neg (by omega)]
        rw [e0]
        refine MergedP.of_eq (mergedP_doneX hM' (fun _ => hX) (fun h5 => absurd h5 (by omega))) ?_
        rw [hYl]; omega
      · have hM' := hM
        rw [h] at hM'
        have := mergedP_doneY_cpy hM' hX h1 hbl
        rw [← h] at this
        exact MergedP.of_eq this (by omega)
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ hq.1 hlv hip hS''
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hq.2.1, hq.2.2.1, hdp, hsp, hmt, h1, hMg⟩ ?_
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · simp only [I3.regs, RegsAre]
      exact ⟨(hq.2.2.2.2 _).trans k9, (hq.2.2.2.2 _).trans k18, (hq.2.2.2.2 _).trans k20,
        (hq.2.2.2.2 _).trans k21, (hq.2.2.2.2 _).trans k23, (hq.2.2.2.2 _).trans k24,
        (hq.2.2.2.2 _).trans k25, (hq.2.2.2.2 _).trans k26, (hq.2.2.2.2 _).trans k27, trivial⟩
  · have hS' := dropS (ph := .b958) hS'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have t344 := sN_w hS'' (show (344, w (xbs m x)) ∈ _ by simp [I3.slots])
    have p24 := rN_n ((hq.2.2.2.2 _).trans k24) (by omega)
    simp only [I3.bud, bF, Callee.memcpy]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p24, s344, t344]
    omega

theorem B10553.leaf_4a94_3 : LeafGoal B10553.plan B10553.plan.cuts[426]! (B10553.plan.leaves addr% B10553 + 0x4a94)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA
  simp only [I3.P] at hP
  have hb := xd_bounds hpre hlv hip hP
  have hbK := xd_bsK hP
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
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  clear hc
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 21 (by decide), r21] at c2
  rw [show (512#64) = w 512 from rfl, w_ult (by omega) (by omega)] at c2
  simp only [decide_eq_true_eq] at c2
  have hK : xK m x ≤ 512 := by omega
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hG, hC, hdp, hsp, hmt, hMg⟩ := hP
  have q24 := rN_n r24 (by omega)
  refine ⟨by simp, ?_, fun m' hm' he hso => ?_⟩
  · dsimp only; simp only [I3.bud]; omega
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hG' := hG.keep hst.2
  have hC' := hC.keep (cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512))
  have k9 := keep_r hm' (by decide) rfl (v 9 (by decide)) r9
  have k18 := keep_r hm' (by decide) rfl (v 18 (by decide)) r18
  have k23 := keep_r hm' (by decide) rfl (v 23 (by decide)) r23
  have k24 := keep_r hm' (by decide) rfl (v 24 (by decide)) r24
  have k25 := keep_r hm' (by decide) rfl (v 25 (by decide)) r25
  have k26 := keep_r hm' (by decide) rfl (v 26 (by decide)) r26
  have k27 := keep_r hm' (by decide) rfl (v 27 (by decide)) r27
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x4ae8 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w (xbs m x) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 19]; show (Sym.init 0 344 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots])
  have g22 : m'.reg (Fin.ofNat 32 22) = w (xbs m x - x 10) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; show (Sym.init 0 304 8).eval _ = _
    exact slot_init hsl (by simp [I3.slots])
  have g10 : m'.reg 10 = cp m 0 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 10]
    show (Sym.ptr 0 424).eval _ = _
    simp only [Sym.eval_ptr]
    rw [show (envF cfg m mh).base 0 = frame cfg m by simp [envF, entryEnv, Env.base], cp, cbase_add]; rfl
  have g11 : m'.reg 11 = ip m (xbs m x) := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.var 20).eval _ = _
    rw [Sym.eval_var, v 20 (by decide), r20]
  have g12 : m'.reg 12 = w (104 * xK m x) := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 12]
    show (Sym.init 0 112 8).eval _ = _
    exact slot_init hsl (by simp [ipSlots])
  have hdn : 0 + xK m x ≤ 512 := by omega
  have hsn : xbs m x + xK m x ≤ len m := by omega
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre hpre hst.1 hG' hC' true g10 g11 g12 hdn hsn
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals have hq := cpyIC hpre hst.1 hpost hG' hC' g10 g11 g12 hdn hsn
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b9b8) := slots_tail (cpyIC_slots hpre hpost g10 g12 hdn rfl hsl') (N := []) trivial (by simp only [I3.slots, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp)
  · rw [memcpy_eq hpost]; dsimp only
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · have hCp : Copied m x Gp Gr G (cpyG Ch G 0 (xbs m x) (xK m x)) :=
      ⟨G, hMg, .inl ⟨hK, rfl, by
        rw [rowsAt_cpyG_in _ _ (Nat.le_refl 0) (Nat.le_refl (0 + xK m x))]; rfl⟩⟩
    refine i3F_of (vars16 x) (vars16_tail _) hpre ?_ hq.1 hlv hip hS''
      ⟨G1, Gp, Chr, Gr, _, G, hctx, hq.2.1, hq.2.2.1, hdp, hsp, hmt, hCp, hK⟩ ?_
    · rw [memcpy_eq hpost]; dsimp only
      rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
    · simp only [I3.regs, RegsAre]
      exact ⟨(hq.2.2.2.2 _).trans k9, (hq.2.2.2.2 _).trans k18, (hq.2.2.2.2 _).trans g19,
        (hq.2.2.2.2 _).trans g22, (hq.2.2.2.2 _).trans k23, (hq.2.2.2.2 _).trans k24,
        (hq.2.2.2.2 _).trans k25, (hq.2.2.2.2 _).trans k26, (hq.2.2.2.2 _).trans k27, trivial⟩
  · have hS' := dropS (ph := .b9b8) hS'' (by simp [I3.slots]) (by simp [I3.slots]) (by simp [I3.slots])
    have p19 := rN_n ((hq.2.2.2.2 _).trans g19) (by omega)
    have p22 := rN_n ((hq.2.2.2.2 _).trans g22) (by omega)
    simp only [I3.bud, bF, Callee.memcpy]
    rw [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hS'.2.2.2.2,
      q24, p19, p22, s344, w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show xK m x < 2 ^ 64 by omega),
      show xbs m x - (xbs m x - x 10) = x 10 by omega]
    omega

end ZesuExec.Fn.SortBlock.C10553
