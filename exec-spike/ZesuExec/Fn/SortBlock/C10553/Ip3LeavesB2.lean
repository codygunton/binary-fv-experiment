import ZesuExec.Fn.SortBlock.C10553.IpMergeLib

/-!
# `sort.block.block__anon_10553`: `lastB`'s comparator and the drop's split search, leaves (S28, P3; plan 392–395)
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

/-- A run's register, its symbolic value read off the leaf's state. -/
local macro "rsym " h:ident : tactic =>
  `(tactic| simp only [SState.reg, reduceIte, Nat.reduceEqDiff, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at $h:ident)

section
variable {m mh m' : Machine} {ss : SState}

private theorem sN_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word}
    (hm : (o, v) ∈ L) : sN o m mh = v.toNat :=
  MergeInPlace.u64_frame (SlotsAre.get hs hm)

private theorem slS_of {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {v : Word}
    (hm : (280, v) ∈ L) : slS m mh = v.toNat :=
  MergeInPlace.u64_frame (SlotsAre.get hs hm)

private theorem rN_of {r : Nat} {v : Word} (h : mh.reg (Fin.ofNat 32 r) = v) : rN r mh = v.toNat := by
  unfold rN; rw [h]

private theorem ev_var {l : List (Nat × Word)} (hr : RegsAre mh l) {r : Nat} {v : Word}
    (hmem : (r, v) ∈ l) (h32 : r < 32) : (Sym.var r).eval (envF cfg m mh) = v := by
  rw [Sym.eval_var, envF_vars cfg m mh r h32]; exact regsAre_get hr hmem

private theorem slot_keep1 (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {o : Nat} {v : Word} (hmem : (o, v) ∈ L)
    (hk : keepB ss.mem o = true) : FrameU64 m' (frame cfg m) o v :=
  frameU64_keep hm hr hk (SlotsAre.get hs hmem)

/-- The search done (`sz = 0`) is the split. -/
private theorem split_of_search' {E : Nat} {key : List Byte → List Byte} {P : RPar} {G : Nat → Nat → Byte}
    {lr lbl bAe ix cur sz : Nat} (h : Search E key P G lr lbl bAe ix cur sz) (hz : sz = 0) :
    Split E key P G lr lbl bAe ix cur := by
  subst hz; exact split_of_search h

private theorem reg_keep1 (hm : Match (envF cfg m mh) ss m') {l : List (Nat × Word)} (hr : RegsAre mh l)
    {r : Nat} {v : Word} (hmem : (r, v) ∈ l) (h32 : r < 32) (hv : ss.reg r = .var r) :
    m'.reg (Fin.ofNat 32 r) = v := by
  rw [ZesuExec.Fn.Rotate.reg_at hm r h32, hv]; exact ev_var hr hmem h32

/-- The frame's temporary element, kept by a run from `SF` writing below offset 424. -/
private theorem tmp_keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    (hw : (ss.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 424)) = true)
    (hc : Common cfg m mh) (h : Pre cfg m) {G : Nat → Nat → Byte} {e : Nat} (hT : TmpIs m mh G e) :
    TmpIs m m' G e :=
  fr_keep (off := 54168) (lo := 0) (hi := 424) (by simp [cfg_fs]) (.inr (by decide))
    (fun _ hj hj' => frame_keep_hi hm hr hw hc h (by omega) hj) hT

end

private theorem ult_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (w a).ult (w b) = true) :
    a < b := by
  rw [w_ult ha hb] at h; exact of_decide_eq_true h

private theorem nult_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : (!(w a).ult (w b)) = true) :
    b ≤ a := by
  rw [w_ult ha hb] at h; simp at h; omega

/-- `items.ptr - 104 + 104·x` is item `x - 1`. -/
private theorem pm_ip {m : Machine} {x : Nat} (hx : 1 ≤ x) : pm m + w x * w 104 = ip m (x - 1) := by
  rw [ptr_mul, BitVec.add_assoc, show 104 * x = 104 + 104 * (x - 1) by omega, ← w_add, ← BitVec.add_assoc (w _),
    show w (2 ^ 64 - 104) + w 104 = 0 by decide]; simp

private theorem w_shr1 {d : Nat} (hd : d < 2 ^ 64) : w d >>> ((BitVec.ofNat 64 1).toNat % 64) = w (d / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, w, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hd]; simp; omega

private theorem w_and1 {d : Nat} (hd : d < 2 ^ 64) : w d &&& BitVec.ofNat 64 1 = w (d % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    Nat.and_one_is_mod]
  omega

private theorem res_mask (b : Bool) (x : Word) :
    (BaLessThan.res b <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) &&& x =
      if b then x else 0 := by
  cases b
  · simp [BaLessThan.res]
  · simp only [BaLessThan.res, if_true]
    rw [show ((1 : Word) <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) =
      BitVec.allOnes 64 by decide, BitVec.allOnes_and]

/-- `binaryFirst`'s branchless update `cur += lt ? sz/2 + sz%2 : 0`. -/
private theorem cur_word (b : Bool) {c d : Nat} (h : c + d < 2 ^ 63) :
    ((BaLessThan.res b <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight ((BitVec.ofNat 64 63).toNat % 64) &&&
        (w (d / 2) + (w d &&& BitVec.ofNat 64 1))) + w c =
      w (if b then c + d / 2 + d % 2 else c) := by
  rw [w_and1 (by omega), res_mask]
  cases b
  · simp
  · simp only [if_true]; rw [w_add, w_add]; congr 1; omega

section
variable {m mh : Machine} {x : Vars}

/-- The bounds of a rolling state, over the variables' abbreviations. -/
private theorem xr_bounds {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2))
    (h : XRoll m mh x F) :
    len m < 2 ^ 26 ∧ xe m x ≤ len m ∧ 0 < xK m x ∧ xbs m x + (xn m x - x 9) * xK m x = x 6 ∧ x 6 ≤ xe m x ∧
      xe m x = pe m (x 1) (x 0) (x 2) ∧ x 5 ≤ x 4 ∧ x 4 ≤ xbs m x ∧ x 5 ≤ xK m x := by
  obtain ⟨G1, Gp, Ch, G, -, -, -, hI, -⟩ := h
  obtain ⟨hK, -, hlbl, hlK, -, hbe, hbs⟩ := hI.1
  refine ⟨len_lt hpre, (pair_bounds hlv hip.2.2).2.2.1, hK, hbs, hbe, rfl, hlbl, ?_, hlK⟩
  show x 4 ≤ (xP m x).bs (x 4) (x 6) (x 9)
  simp only [RPar.bs]; omega

end

/-! ## The number of A blocks against the block size -/

/-- `block_size · buffer_size > L`, `buffer_size ≤ 2 · block_size`, `block_size ≥ 2`. -/
private theorem blk_facts {L s : Nat} (hs : IsSqrt L s) (hL : 512 ≤ L) :
    L + 1 ≤ ipBlk L s * ipBuf L s ∧ ipBuf L s ≤ 2 * ipBlk L s ∧ 2 ≤ ipBlk L s := by
  have h22 := sqrt_ge hs hL
  have hd := div_sqrt_le hs (by omega)
  have hB : 0 < ipBuf L s := Nat.succ_pos _
  have hBle : ipBuf L s ≤ s + 3 := by unfold ipBuf; omega
  have h1 := Nat.div_add_mod L (ipBuf L s)
  have h2 := Nat.mod_lt L hB
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
  have hsq : t * (t + 6) ≤ (t + 3) * (t + 3) := by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hq : t ≤ L / ipBuf L (t + 3) := (Nat.le_div_iff_mul_le hB).2 (by
    have e1 : t * ipBuf L (t + 3) ≤ t * (t + 6) := Nat.mul_le_mul_left t (by omega)
    have e2 := hs.1
    omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold ipBlk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  · unfold ipBlk; omega
  · unfold ipBlk; omega

section
variable {m : Machine} {x : Vars}

/-- At most `2 · block_size` full A blocks; `block_size ≥ 2`. -/
private theorem n_le_K (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) :
    xn m x ≤ 2 * xK m x ∧ 2 ≤ xK m x := by
  obtain ⟨hKB, hBK, hK2⟩ := blk_facts hip.2.1 hip.1
  have hD : 0 < x 1 := hlv.1
  have hpb := (lv_succ (S := sS m (x 1)) (R := sR m (x 1)) hD (x 0) (2 * x 2)).1
  have hpab : xmA m x - xa m x ≤ lS m (x 1) (x 0) + 1 := by
    have hia : lv (sS m (x 1)) (sR m (x 1)) (x 1) (x 0) (2 * x 2) ≤ xa m x := by
      show _ ≤ ia m (x 1) (x 0) (x 3) (x 2)
      unfold ia; split
      · rename_i h; rw [h]; simp [lv, decAt]
      · exact Nat.le_refl _
    have hL : lS m (x 1) (x 0) = decAt (sS m (x 1)) (sR m (x 1)) (x 1) (x 0) := rfl
    show lv (sS m (x 1)) (sR m (x 1)) (x 1) (x 0) (2 * x 2 + 1) - xa m x ≤ _
    split at hpb <;> omega
  have hKpos : 0 < xK m x := by show 0 < ipBlk _ _; omega
  refine ⟨?_, hK2⟩
  show (xmA m x - xa m x) / xK m x ≤ _
  have h1 : (xmA m x - xa m x) / xK m x ≤ (lS m (x 1) (x 0) + 1) / xK m x := Nat.div_le_div_right hpab
  have h2 : (lS m (x 1) (x 0) + 1) / xK m x ≤ ipBuf (lS m (x 1) (x 0)) (x 3) :=
    Nat.div_le_of_le_mul hKB
  have h3 : ipBuf (lS m (x 1) (x 0)) (x 3) ≤ 2 * xK m x := hBK
  omega

end

/-! ## The comparator on an item (`a0`) and a frame element (`a1`) -/

section
variable {m mh m'' : Machine}

/-- The comparator's `Pre` on item `e` (`a0`) and the frame element at `off` (`a1`). -/
private theorem callVF_pre {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) {e : Nat} (he : e < len m)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = frame cfg m + w off)
    (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hdj := h.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have t0 : (ip m e + w 80).toNat = (ptr m).toNat + 104 * e + 80 := by
    rw [add_w_add]; have := field_toNat h he (j := 80) (by decide); rw [cfgE] at this; omega
  have t1 : (frame cfg m + w off + w 80).toNat = (frame cfg m).toNat + off + 80 := by
    rw [add_w_add, frame_addr h (by omega)]; omega
  refine call_pre_gen h hc ha0 ha1 t0 t1 (by have := field_ok h hI he; rwa [cfgE] at this)
    (field_ok_frame h hc (by omega)) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

/-- After the comparator on item `e` (`a0`) and the frame element at `off` (`a1`). -/
private theorem callVF_post {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G Gv : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) {e ev : Nat} (he : e < len m)
    (hv : FrIs m mh off Gv ev)
    (ha0 : mh.reg 10 = ip m e) (ha1 : mh.reg 11 = frame cfg m + w off)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' G ∧ FrIs m m'' off Gv ev ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E G e) (row cfg.E Gv ev)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  have hfs := cfg.fs_le
  have hq := call_post_gen h hc hp
  refine ⟨hq.1, hI.keep fun e' he' o ho => hq.2.1 _ (fun hx => items_not_stack h (in_items h he' ho)
      (in_low_208 hx)), hv.keep fun e' he' o ho => hq.2.1 _ (fun hx => ?_), ?_, hq.2.2.2.1,
    hq.2.2.2.2⟩
  · obtain rfl : e' = 0 := by omega
    rw [add_w_add] at hx
    exact frame_off_call h (by simp only [cfgE] at *; omega) hx
  · rw [hq.2.2.1, ha0, ha1]
    have k1 := key_at hI he
    have k2 := key_at hv (show 0 < 1 by decide)
    rw [show ip m e = ptr m + w (cfg.E * e) by rw [cfgE]]
    rw [k1, show frame cfg m + w off = frame cfg m + w off + w (cfg.E * 0) by simp, k2]
    rfl

/-- The cache across a comparator call. -/
private theorem cache_call (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) :
    CacheIs m m'' Ch := by
  have hfr : BaLessThan.frame mh = low cfg m := by
    unfold BaLessThan.frame; rw [hc.2.1]; exact low_eq h
  exact cacheQ_call h (fun x hx => hp.1.2.1 x (by rw [hfr]; exact hx)) hC

/-- `memcpy`'s `Pre` for item `e` into the frame element at `off`. -/
private theorem cpyF_pre {off : Nat} (hoff : off + 104 ≤ 0xd5a8) (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    {e : Nat} (he : e < len m) (h10 : mh.reg 10 = frame cfg m + w off) (h11 : mh.reg 11 = ip m e)
    (h12 : mh.reg 12 = w 104) (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hfs := cfg.fs_le
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  simp only [cfgE] at hfit hram
  have h12' : (mh.reg 12).toNat = 104 := by rw [h12]; rfl
  refine cpy_pre hra hc.2.2.2.2.2.2 fun _ => ?_
  rw [h12']
  have hs := Nat.mul_le_mul_left 104 (show e + 1 ≤ len m by omega)
  have t10 : (mh.reg 10).toNat = (frame cfg m).toNat + off := by
    rw [h10]; exact frame_addr h (by simp only [cfg_fs]; omega)
  have t11 : (mh.reg 11).toNat = (ptr m).toNat + 104 * e := by rw [h11]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega,
    by simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega⟩, fun i hi => ?_⟩
  · rw [h11, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · rw [h10, add_w_add, frame_eq_low h (by simp only [cfg_fs]; omega)]
    exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

end

/-! ## `B10553+0x44b0`: infeasible leaves (`lastB.start <u lastB.end` both ways) -/

-- infeasible (arithmetic)
theorem B10553.leaf_44b0_0 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval] at c1 c2
  exact absurd c1 (by simpa using c2)

-- infeasible (arithmetic)
theorem B10553.leaf_44b0_1 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[1]! := by
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval] at c1 c2
  exact absurd c1 (by simpa using c2)

-- infeasible (arithmetic)
theorem B10553.leaf_44b0_5 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[5]! := by
  leaf_intro
  intro m mh hA hc
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval] at c1 c2
  exact absurd c2 (by simpa using c1)

/-! ## `B10553+0x44b0` → `B10553+0x44d0`: `lastB` nonempty, the search starts -/

theorem B10553.leaf_44b0_2 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v22 := ev_var (m := m) hr (r := 22) (v := w (xlb0 m x)) (by simp [I3.regs]) (by decide)
  have v26 := ev_var (m := m) hr (r := 26) (v := w (xlb1 m x)) (by simp [I3.regs]) (by decide)
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, v22, v26] at c1
  have hl0 : xlb0 m x ≤ xbs m x := by unfold xlb0; split <;> omega
  have hl1 : xlb1 m x ≤ xbs m x := by unfold xlb1; split <;> omega
  have hlt := ult_w (by omega) (by omega) c1
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by
    simp only [xlb0, xlb1, if_pos h] at hlt; exact absurd hlt (by omega)
  have e0 : xlb0 m x = xbs m x - x 5 := if_neg h04
  have e1 : xlb1 m x = xbs m x := if_neg h04
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT⟩ := hP
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hT' := tmp_keep hm (by decide) (by rfl) hcom hpre hT
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) :=
    slotsAre_keep hm (by decide) (by rfl) hsl
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (x 5)), (23, w (xK m x)), (24, w (xbs m x - x 5)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl,
      (reg_keep1 hm hr (v := w (xlb1 m x)) (by simp [I3.regs]) (by decide) rfl).trans (by rw [e1]),
      reg_keep1 hm hr (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 23 (by decide)]
      exact slot_init hsl (by simp [ipSlots])
    · rw [ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)]
      show (Sym.var 22).eval _ = _
      rw [v22, e0]
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then xbs m x - x 5 else if j = 11 then x 5 else x j) .b3a0 :=
    ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hD, hT', search_start hI,
      show 0 < x 5 by omega⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then xbs m x - x 5 else if j = 11 then x 5 else x j)
      (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 21) (regsAre_get hR' (v := w (x 5)) (by simp)),
      rN_of (r := 19) (regsAre_get hr (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hr (v := w (x 5)) (by simp [I3.regs]))]
    omega

/-! ## `B10553+0x44d0` → the comparator on `lastB[cur + sz/2]` and the temporary `v` -/

theorem B10553.leaf_44d0_0 : LeafGoal B10553.plan B10553.plan.cuts[394]! (B10553.plan.leaves addr% B10553 + 0x44d0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  clear hA hc
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT, hS, hpos⟩ := hP
  have hS2 : x 10 + x 11 ≤ xbs m x := hS.2.1
  have hel : x 10 + x 11 / 2 < len m := by
    have : x 11 / 2 < x 11 := by omega
    omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [I3.env] at hm' hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hsl' := slotsAre_keep hm' (by decide) (by rfl) hsl
  have hC' := cache_keep hm' (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hT' := tmp_keep hm' (by decide) (by rfl) hcom hpre hT
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x44f0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  have g10 : m'.reg 10 = ip m (x 10 + x 11 / 2) := by
    have := ZesuExec.Fn.Rotate.reg_at hm' 10 (by decide)
    rsym this
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 9 (by decide), v 24 (by decide),
      v 21 (by decide), v 27 (by decide), r9, r24, r21, r27] at this
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, this, w_shr1 (by omega), w_mul, w_mul,
      add_w_add, add_w_add]
    show ptr m + w _ = ptr m + w _
    congr 2; omega
  have g11 : m'.reg 11 = frame cfg m + w 54168 := by
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, ZesuExec.Fn.Rotate.reg_at hm' 11]
    show (Sym.ptr 0 54168).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have hR' : RegsAre m' (I3.regs m x .b3c0) := by
    simp only [I3.regs, RegsAre]
    refine ⟨reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm' hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    have := ZesuExec.Fn.Rotate.reg_at hm' 22 (by decide)
    rsym this
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 21 (by decide), r21] at this
    rw [this, w_shr1 (by omega)]
  have hG' := hG.keep hst.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact callVF_pre (off := 54168) (by simp [cfg_fs]) hpre hst.1 hG' hel g10 g11
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := callVF_post (off := 54168) (by simp [cfg_fs]) hpre hst.1 hG' hel hT' g10 g11 hpost
  · rw [hq.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  · refine i3F_of (vars16 x) (vars16_tail x) hpre
      (by rw [hq.2.2.2.2.1, show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
      hq.1 hlv hip (slotsW_call hpre hst.1 hpost hsl' rfl) ?_ (regsW_call hq.2.2.2.2.2 rfl hR')
    exact ⟨G1, Gp, Ch, G, hctx, hq.2.1, cache_call hpre hst.1 hpost (hCh.keep hC'), hI, hB, hix, hD, hq.2.2.1, hS, hpos,
      hq.2.2.2.1⟩
  · have hsl'' := slotsW_call hpre hst.1 hpost hsl' rfl
    have hR'' := regsW_call hq.2.2.2.2.2 rfl hR'
    simp only [I3.bud, bF, bI0, psi, ltC, BaLessThan.bound]
    rw [slS_of hsl'' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl'' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl'' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl'' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl'' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR'' (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR'' (v := w (x 11 / 2)) (by simp [I3.regs])),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hR (v := w (x 11)) (by simp [I3.regs]))]
    rw [w_toNat (show x 11 / 2 < 2 ^ 64 by omega), w_toNat (show x 11 < 2 ^ 64 by omega)]
    omega

/-! ## `B10553+0x44f0`: one step of `binaryFirst` -/

theorem B10553.leaf_44f0_0 : LeafGoal B10553.plan B10553.plan.cuts[395]! (B10553.plan.leaves addr% B10553 + 0x44f0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT, hS, hpos, h10⟩ := hP
  have hS2 : x 10 + x 11 ≤ xbs m x := hS.2.1
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22] at c1
  have hz : x 11 / 2 ≠ 0 := fun h => by rw [h] at c1; simp [w] at c1
  have hS' : Search cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9)
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) (x 11 / 2) := by
    split
    · exact search_lt' hI hS hpos (by assumption)
    · exact search_nlt' hI hS hpos (Bool.eq_false_iff.mpr ‹_›)
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hT' := tmp_keep hm (by decide) (by rfl) hcom hpre hT
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b3c0) :=
    slotsAre_keep hm (by decide) (by rfl) hsl
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (x 11 / 2)), (23, w (xK m x)),
      (24, w (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide)]
      show (Sym.var 22).eval _ = _
      rw [Sym.eval_var, v 22 (by decide), r22]
    · have := ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)
      rsym this
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 22 (by decide),
        v 21 (by decide), v 24 (by decide), r22, r21, r24] at this
      rw [this]
      simp only [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
      exact cur_word _ (by omega)
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then x 11 / 2 else x j) .b3a0 :=
    ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hD, hT', hS', show 0 < x 11 / 2 by omega⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then x 11 / 2 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 21) (regsAre_get hR' (v := w (x 11 / 2)) (by simp)),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR (v := w (x 11 / 2)) (by simp [I3.regs]))]
    omega

/-! ## `B10553+0x44f0` → `B10553+0x4540`: the search done, a single remaining A block -/

theorem B10553.leaf_44f0_2 : LeafGoal B10553.plan B10553.plan.cuts[395]! (B10553.plan.leaves addr% B10553 + 0x44f0)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT, hS, hpos, h10⟩ := hP
  have hS2 : x 10 + x 11 ≤ xbs m x := hS.2.1
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, beq_iff_eq] at c1
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, s344, s408, v 23 (by decide), r23,
    w_add] at c2
  have hz : x 11 / 2 = 0 := by
    have := congrArg BitVec.toNat c1
    rw [w_toNat (by omega)] at this; exact this
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hge := nult_w (by omega) (by omega) c2
  have hn1 : (xP m x).n - x 9 = 1 := by
    have : xn m x - x 9 ≤ 1 := by
      rcases Nat.lt_or_ge 1 (xn m x - x 9) with hc' | hc'
      · have := Nat.mul_le_mul_right (xK m x) (show 2 ≤ xn m x - x 9 by omega)
        omega
      · exact hc'
    show xn m x - x 9 = 1
    omega
  have hS' : Search cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9)
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) (x 11 / 2) := by
    split
    · exact search_lt' hI hS hpos (by assumption)
    · exact search_nlt' hI hS hpos (Bool.eq_false_iff.mpr ‹_›)
  have hSp : Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9)
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) := by
    exact split_of_search' hS' hz
  have hMin : MinTag cfg.E cfg.key (xP m x) G (xbs m x) ((xP m x).n - x 9) (xbs m x) := by
    rw [hn1]
    exact ⟨0, by omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using MergeInPlace.leBy_refl _⟩
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b410) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, s344, v 23 (by decide), r23, w_add]
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (xbs m x)), (23, w (xK m x)),
      (24, w (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide)]
      exact s344
    · have := ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)
      rsym this
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 22 (by decide),
        v 21 (by decide), v 24 (by decide), r22, r21, r24] at this
      rw [this]
      simp only [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
      exact cur_word _ (by omega)
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then xbs m x else x j) .b410 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, ⟨hI, hB, hix, hD⟩, hSp, hMin, rfl, rfl⟩
  have hsp1 := hSp.1
  have hsp2 := hSp.2.1
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then xbs m x else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (if lt3 G (x 10 + x 11 / 2) (x 9) then
        x 10 + x 11 / 2 + x 11 % 2 else x 10)) (by simp)),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR (v := w (x 11 / 2)) (by simp [I3.regs]))]
    generalize (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) = c at hsp1 hsp2 ⊢
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    have hbsx : (xP m x).bs (x 4) (x 6) (x 9) = xbs m x := rfl
    have hKi : xK m x = iK m (x 1) (x 0) (x 3) := rfl
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    simp only [w_toNat (show c < 2 ^ 64 by omega), w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 11 / 2 < 2 ^ 64 by omega)]
    have hsp1' : xbs m x - x 5 ≤ c := hsp1
    by_cases hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true <;>
      simp only [hu, ↓reduceIte, Bool.false_eq_true] <;> omega

/-! ## `B10553+0x44f0` → `B10553+0x475c`: the search done, the `minA` scan starts -/

theorem B10553.leaf_44f0_1 : LeafGoal B10553.plan B10553.plan.cuts[395]! (B10553.plan.leaves addr% B10553 + 0x44f0)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have hnK := n_le_K hlv hip
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT, hS, hpos, h10⟩ := hP
  have hS2 : x 10 + x 11 ≤ xbs m x := hS.2.1
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, Sym.eval_var, Sym.eval_lit, v 22 (by decide), r22, beq_iff_eq] at c1
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, s344, s408, v 23 (by decide), r23,
    w_add] at c2
  have hz : x 11 / 2 = 0 := by
    have := congrArg BitVec.toNat c1
    rw [w_toNat (by omega)] at this; exact this
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hlt := ult_w (by omega) (by omega) c2
  have hn2 : 1 < (xP m x).n - x 9 := by
    show 1 < xn m x - x 9
    rcases Nat.lt_or_ge 1 (xn m x - x 9) with hc' | hc'
    · exact hc'
    · have := Nat.mul_le_mul_right (xK m x) hc'
      omega
  have hS' : Search cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9)
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) (x 11 / 2) := by
    split
    · exact search_lt' hI hS hpos (by assumption)
    · exact search_nlt' hI hS hpos (Bool.eq_false_iff.mpr ‹_›)
  have hSp : Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9)
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) :=
    split_of_search' hS' hz
  have hMin : MinTag cfg.E cfg.key (xP m x) G (xbs m x) 1 (xbs m x) :=
    ⟨0, by omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using MergeInPlace.leBy_refl _⟩
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b62c) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, s344, v 23 (by decide), r23, w_add]
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (xbs m x)), (22, w (xbs m x + 1 * xK m x)), (23, w (xK m x)),
      (24, w (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)), (25, pm m),
      (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide)]
      exact s344
    · have := ZesuExec.Fn.Rotate.reg_at hm 22 (by decide)
      rsym this
      simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, s344, v 23 (by decide), r23, w_add] at this
      rw [this, Nat.one_mul]
    · have := ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)
      rsym this
      simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v 10 (by decide), v 22 (by decide),
        v 21 (by decide), v 24 (by decide), r22, r21, r24] at this
      rw [this]
      simp only [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl, h10]
      exact cur_word _ (by omega)
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then xbs m x else if j = 12 then 1 else x j) .b62c :=
    ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hD, hSp, Nat.le_refl 1, hn2, hMin⟩
  have hsp1 := hSp.1
  have hsp2 := hSp.2.1
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then
      (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10)
      else if j = 11 then xbs m x else if j = 12 then 1 else x j) (vars16_tail _) hpre he hst.1 hlv hip
      hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl' (o := 408) (v := w (x 6)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x + 1 * xK m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (if lt3 G (x 10 + x 11 / 2) (x 9) then
        x 10 + x 11 / 2 + x 11 % 2 else x 10)) (by simp)),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 22) (regsAre_get hR (v := w (x 11 / 2)) (by simp [I3.regs]))]
    generalize (if lt3 G (x 10 + x 11 / 2) (x 9) then x 10 + x 11 / 2 + x 11 % 2 else x 10) = c at hsp1 hsp2 ⊢
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    have hKi : xK m x = iK m (x 1) (x 0) (x 3) := rfl
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hbsx : (xP m x).bs (x 4) (x 6) (x 9) = xbs m x := rfl
    have hxn : xn m x = (xP m x).n := rfl
    have hmul : (xn m x - x 9) * xK m x ≤ xK m x * xn m x := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hd : (x 6 - (xbs m x + 1 * xK m x)) / iK m (x 1) (x 0) (x 3) ≤ xn m x :=
      Nat.div_le_of_le_mul (by rw [← hKi]; omega)
    simp only [w_toNat (show c < 2 ^ 64 by omega), w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 11 / 2 < 2 ^ 64 by omega),
      w_toNat (show x 6 < 2 ^ 64 by omega), w_toNat (show xbs m x + 1 * xK m x < 2 ^ 64 by omega)]
    have hsp1' : xbs m x - x 5 ≤ c := hsp1
    by_cases hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true <;>
      simp only [hu, ↓reduceIte, Bool.false_eq_true] <;> omega

/-! ## `B10553+0x44b0` with `lastB` empty: the split is `blockA.start` -/

/-- `lastB.end ≤ lastB.start` at `B10553+0x44b0`: `lastB` is empty and its registers are `blockA.start`
(before the first roll or drop, `ix = 0 ∧ lr = 0`, the drop needs `blockB` empty, so
`blockA.end = mA = e`, against `mA < e`). -/
private theorem b380_lbl0 {m mh : Machine} {x : Vars} (hpre : Pre cfg m) (hlv : LvOk m (x 0) (x 1))
    (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (hP : I3.P m mh x .b380) (hge : xlb1 m x ≤ xlb0 m x) :
    xlb1 m x = xbs m x ∧ x 5 = 0 := by
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  obtain ⟨G1, Gp, Ch, G, hctx, -, -, hI, hB, -, hD, -⟩ := hP
  have hxe : xe m x = (xP m x).e := rfl
  by_cases h04 : x 9 = 0 ∧ x 4 = 0
  · exfalso
    have h6 : x 6 = (xP m x).mA + x 4 := hI.2.2.2.2.2.2.2.2.2 h04.1
    obtain ⟨-, -, -, -, -, hK, -, hmae, -⟩ := hctx.2.2
    change 0 < (xP m x).K at hK
    change (xP m x).mA < (xP m x).e at hmae
    rcases hD with ⟨h0, -⟩ | hbb
    · omega
    · rcases hB with ⟨h1, h2⟩ | ⟨-, h2⟩
      · omega
      · omega
  · have e0 : xlb0 m x = xbs m x - x 5 := if_neg h04
    have e1 : xlb1 m x = xbs m x := if_neg h04
    exact ⟨e1, by omega⟩

theorem B10553.leaf_44b0_3 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r25, r26, r27, -⟩ := q
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots])
  have s296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (xK m x) := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_var, v 22 (by decide), v 26 (by decide), r22, r26] at c1
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s344, s408, s296, w_add] at c3
  have hP0 := hP
  simp only [I3.P] at hP0
  have hb := xr_bounds hpre hlv hip hP0
  have hnK := n_le_K hlv hip
  have hl0 : xlb0 m x ≤ xbs m x := by unfold xlb0; split <;> omega
  have hl1 : xlb1 m x ≤ xbs m x := by unfold xlb1; split <;> omega
  obtain ⟨e1, h5⟩ := b380_lbl0 hpre hlv hip hP (nult_w (by omega) (by omega) c1)
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT⟩ := hP0
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hlt := ult_w (by omega) (by omega) c3
  have hn2 : 1 < (xP m x).n - x 9 := by
    show 1 < xn m x - x 9
    rcases Nat.lt_or_ge 1 (xn m x - x 9) with hc' | hc'
    · exact hc'
    · have := Nat.mul_le_mul_right (xK m x) hc'
      omega
  have hbsx : (xP m x).bs (x 4) (x 6) (x 9) = xbs m x := rfl
  have hSp : Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (xbs m x) := by
    refine ⟨by omega, Nat.le_refl _, fun y hy => ?_, fun y hy => ?_⟩
    · rw [show xbs m x - ((xP m x).bs (x 4) (x 6) (x 9) - x 5) = 0 by omega] at hy
      simp [rowsAt] at hy
    · rw [show (xP m x).bs (x 4) (x 6) (x 9) - xbs m x = 0 by omega] at hy
      simp [rowsAt] at hy
  have hMin : MinTag cfg.E cfg.key (xP m x) G (xbs m x) 1 (xbs m x) :=
    ⟨0, by omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using MergeInPlace.leBy_refl _⟩
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b62c) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, s344, s296, w_add]
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (xbs m x)), (22, w (xbs m x + 1 * xK m x)), (23, w (xK m x)),
      (24, w (xbs m x)), (25, pm m), (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      (reg_keep1 hm hR (v := w (xlb1 m x)) (by simp [I3.regs]) (by decide) rfl).trans (by rw [e1]),
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide)]
      exact s344
    · have := ZesuExec.Fn.Rotate.reg_at hm 22 (by decide)
      rsym this
      simp only [Sym.eval_bin, BinOp.eval, s344, s296, w_add] at this
      rw [this, Nat.one_mul]
    · rw [ZesuExec.Fn.Rotate.reg_at hm 23 (by decide)]
      exact s296
    · rw [ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)]
      show (Sym.var 26).eval _ = _
      rw [Sym.eval_var, v 26 (by decide), r26, e1]
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then xbs m x
      else if j = 11 then xbs m x else if j = 12 then 1 else x j) .b62c :=
    ⟨G1, Gp, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hD, hSp, Nat.le_refl 1, hn2, hMin⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then xbs m x
      else if j = 11 then xbs m x else if j = 12 then 1 else x j) (vars16_tail _) hpre he hst.1 hlv hip
      hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      sN_of hsl' (o := 408) (v := w (x 6)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x + 1 * xK m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hR (v := w (x 5)) (by simp [I3.regs]))]
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    have hKi : xK m x = iK m (x 1) (x 0) (x 3) := rfl
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hxn : xn m x = (xP m x).n := rfl
    have hmul : (xn m x - x 9) * xK m x ≤ xK m x * xn m x := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hd : (x 6 - (xbs m x + 1 * xK m x)) / iK m (x 1) (x 0) (x 3) ≤ xn m x :=
      Nat.div_le_of_le_mul (by rw [← hKi]; omega)
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show x 6 < 2 ^ 64 by omega), w_toNat (show xbs m x + 1 * xK m x < 2 ^ 64 by omega)]
    by_cases hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true <;>
      simp only [hu, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem B10553.leaf_44b0_4 : LeafGoal B10553.plan B10553.plan.cuts[393]! (B10553.plan.leaves addr% B10553 + 0x44b0)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r25, r26, r27, -⟩ := q
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have s408 : (Sym.init 0 408 8).eval (envF cfg m mh) = w (x 6) := slot_init hsl (by simp [I3.slots])
  have s296 : (Sym.init 0 296 8).eval (envF cfg m mh) = w (xK m x) := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_var, v 22 (by decide), v 26 (by decide), r22, r26] at c1
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s344, s408, s296, w_add] at c3
  have hP0 := hP
  simp only [I3.P] at hP0
  have hb := xr_bounds hpre hlv hip hP0
  have hl0 : xlb0 m x ≤ xbs m x := by unfold xlb0; split <;> omega
  have hl1 : xlb1 m x ≤ xbs m x := by unfold xlb1; split <;> omega
  obtain ⟨e1, h5⟩ := b380_lbl0 hpre hlv hip hP (nult_w (by omega) (by omega) c1)
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, hD, hT⟩ := hP0
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hge := nult_w (by omega) (by omega) c3
  have hn1 : (xP m x).n - x 9 = 1 := by
    have : xn m x - x 9 ≤ 1 := by
      rcases Nat.lt_or_ge 1 (xn m x - x 9) with hc' | hc'
      · have := Nat.mul_le_mul_right (xK m x) (show 2 ≤ xn m x - x 9 by omega)
        omega
      · exact hc'
    show xn m x - x 9 = 1
    omega
  have hbsx : (xP m x).bs (x 4) (x 6) (x 9) = xbs m x := rfl
  have hSp : Split cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (xbs m x) := by
    refine ⟨by omega, Nat.le_refl _, fun y hy => ?_, fun y hy => ?_⟩
    · rw [show xbs m x - ((xP m x).bs (x 4) (x 6) (x 9) - x 5) = 0 by omega] at hy
      simp [rowsAt] at hy
    · rw [show (xP m x).bs (x 4) (x 6) (x 9) - xbs m x = 0 by omega] at hy
      simp [rowsAt] at hy
  have hMin : MinTag cfg.E cfg.key (xP m x) G (xbs m x) ((xP m x).n - x 9) (xbs m x) := by
    rw [hn1]
    exact ⟨0, by omega, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using MergeInPlace.leBy_refl _⟩
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b410) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    simp only [Sym.eval_bin, BinOp.eval, s344, s296, w_add]
  have hR' : RegsAre m' [(9, ptr m + w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)),
      (20, w (104 * xbs m x)), (21, w (xbs m x)), (23, w (xK m x)),
      (24, w (xbs m x)), (25, pm m), (26, w (xbs m x)), (27, w 104)] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      (reg_keep1 hm hR (v := w (xlb1 m x)) (by simp [I3.regs]) (by decide) rfl).trans (by rw [e1]),
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, trivial⟩
    · rw [ZesuExec.Fn.Rotate.reg_at hm 21 (by decide)]
      exact s344
    · rw [ZesuExec.Fn.Rotate.reg_at hm 23 (by decide)]
      exact s296
    · rw [ZesuExec.Fn.Rotate.reg_at hm 24 (by decide)]
      show (Sym.var 26).eval _ = _
      rw [Sym.eval_var, v 26 (by decide), r26, e1]
  have hP' : I3.P m m' (vars16 fun j => if j = 10 then xbs m x
      else if j = 11 then xbs m x else x j) .b410 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, ⟨hI, hB, hix, hD⟩, hSp, hMin, rfl, rfl⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 10 then xbs m x
      else if j = 11 then xbs m x else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      sN_of hsl' (o := 296) (v := w (iK m (x 1) (x 0) (x 3))) (by simp [ipSlots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 24) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 19) (regsAre_get hR (v := w (xla m x)) (by simp [I3.regs])),
      rN_of (r := 21) (regsAre_get hR (v := w (x 5)) (by simp [I3.regs]))]
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    have hKi : xK m x = iK m (x 1) (x 0) (x 3) := rfl
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show iK m (x 1) (x 0) (x 3) < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega)]
    by_cases hu : ((w (x 7)).toNat != (w (x 8)).toNat) = true <;>
      simp only [hu, ↓reduceIte, Bool.false_eq_true] <;> omega

/-! ## `B10553+0x446c` → `memcpy` of block `ix`'s first element into the temporary (the drop) -/

theorem B10553.leaf_446c_0 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have c1 := hc _ List.mem_cons_self
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide),
    beq_iff_eq] at c1
  have hlt := res_eq (by rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl]; exact h10) c1
  have hDC : DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) := .inl ⟨h5, hlt⟩
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  have hel : x 9 < len m := by
    obtain ⟨-, -, -, -, -, -, -, -, hna, -⟩ := hctx.2.2
    change (xP m x).n ≤ (xP m x).a at hna
    have hrb := roll_bounds hI hctx.2.2
    have : xn m x = (xP m x).n := rfl
    have : xe m x = (xP m x).e := rfl
    omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    rw [Sym.eval_var, v 24 (by decide), r24]
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr'; omega)]
    simp at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact v _ (by decide)
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x44b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 54168 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.ptr 0 54168).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ip m (x 9) := by
    have := ZesuExec.Fn.Rotate.reg_at hm 11 (by decide)
    rsym this
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 23 (by decide), r9, r23] at this
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, this, add_w_add]
    show ptr m + w _ = ptr m + w _
    congr 2; omega
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm 12]; rfl
  have hG' := hG.keep hst.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyF_pre (off := 54168) (by decide) hpre hst.1 hG' hel g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hV'', hfk, hsk, hrk⟩ := cpy_fr (off := 54168) (e := x 9) (by decide) hpre hst.1 hpost hG' hel g10 g11 g12
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x44b0 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) := hsk (by simp [ipSlots, ipPull, I3.slots, lvSlots]) hsl'
  · exact hpc''
  · refine i3F_of (vars16 x) (vars16_tail x) hpre hpc'' hcom'' hlv hip hS''
      ⟨G1, Gp, Ch, G, hctx, hI'', (hCh.keep hC).keep fun e he o ho => ?_, hI, hB, hix, hDC, hV''⟩ ?_
    · rw [cbase_add]
      exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega) (.inl (by simp only [cfgE] at *; omega))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hrk _).trans ((hkr 9 (by simp)).trans r9), (hrk _).trans ((hkr 18 (by simp)).trans r18),
        (hrk _).trans ((hkr 19 (by simp)).trans r19), (hrk _).trans ((hkr 20 (by simp)).trans r20),
        (hrk _).trans ((hkr 21 (by simp)).trans r21), (hrk _).trans ((hkr 22 (by simp)).trans r22),
        (hrk _).trans ((hkr 25 (by simp)).trans r25), (hrk _).trans ((hkr 26 (by simp)).trans r26),
        (hrk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
  · simp only [I3.bud, bF, bI0, psi, Callee.memcpy]
    rw [slS_of hS'' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hS'' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hS'' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hS'' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hS'' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) ((hrk _).trans ((hkr 19 (by simp)).trans r19)),
      rN_of (r := 21) ((hrk _).trans ((hkr 21 (by simp)).trans r21)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    omega

/-! ## `B10553+0x446c` → `memcpy` into the temporary with `blockB` empty (the drop) -/

theorem B10553.leaf_446c_5 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[5]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (x 7) := slot_init hsl (by simp [I3.slots])
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (x 8) := slot_init hsl (by simp [I3.slots])
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [I3.env, SBool.eval, s200, s208, beq_iff_eq] at c2
  have hxe : xe m x = (xP m x).e := rfl
  have h78 : x 7 = x 8 := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have := congrArg BitVec.toNat c2
      rw [w_toNat (by omega), w_toNat (by omega)] at this
      omega
    · exact h1
  have hDC : DropCond cfg.E cfg.key (xP m x) G (x 4) (x 5) (x 6) (x 9) (x 7) (x 8) := .inr h78
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  have hel : x 9 < len m := by
    obtain ⟨-, -, -, -, -, -, -, -, hna, -⟩ := hctx.2.2
    change (xP m x).n ≤ (xP m x).a at hna
    have hrb := roll_bounds hI hctx.2.2
    have : xn m x = (xP m x).n := rfl
    omega
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    refine ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      frameU64_val hm (by decide) rfl (by omega) ?_,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
    rw [Sym.eval_var, v 24 (by decide), r24]
  have hkr : ∀ r ∈ [9, 18, 19, 20, 21, 22, 25, 26, 27], m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r) := by
    intro r hr'
    rw [ZesuExec.Fn.Rotate.reg_at hm r (by simp at hr'; omega)]
    simp at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact v _ (by decide)
  have g1 : m'.reg (Fin.ofNat 32 1) = w addr% B10553 + 0x44b0 := by rw [ZesuExec.Fn.Rotate.reg_at hm 1]; rfl
  have g10 : m'.reg 10 = frame cfg m + w 54168 := by
    rw [show m'.reg 10 = m'.reg (Fin.ofNat 32 10) from rfl, ZesuExec.Fn.Rotate.reg_at hm 10]
    show (Sym.ptr 0 54168).eval _ = _
    simp [Sym.eval, envF, entryEnv, Env.base]
  have g11 : m'.reg 11 = ip m (x 9) := by
    have := ZesuExec.Fn.Rotate.reg_at hm 11 (by decide)
    rsym this
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, v 9 (by decide), v 23 (by decide), r9, r23] at this
    rw [show m'.reg 11 = m'.reg (Fin.ofNat 32 11) from rfl, this, add_w_add]
    show ptr m + w _ = ptr m + w _
    congr 2; omega
  have g12 : m'.reg 12 = w 104 := by
    rw [show m'.reg 12 = m'.reg (Fin.ofNat 32 12) from rfl, ZesuExec.Fn.Rotate.reg_at hm 12]; rfl
  have hG' := hG.keep hst.2
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyF_pre (off := 54168) (by decide) hpre hst.1 hG' hel g10 g11 g12
      (by unfold RetAligned; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hV'', hfk, hsk, hrk⟩ := cpy_fr (off := 54168) (e := x 9) (by decide) hpre hst.1 hpost hG' hel g10 g11 g12
  all_goals have hpc'' : m''.pc.toNat = addr% B10553 + 0x44b0 := by rw [memcpy_eq hpost]; dsimp only; rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]; decide
  all_goals have hS'' : SlotsAre m'' (frame cfg m) (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .b380) := hsk (by simp [ipSlots, ipPull, I3.slots, lvSlots]) hsl'
  · exact hpc''
  · refine i3F_of (vars16 x) (vars16_tail x) hpre hpc'' hcom'' hlv hip hS''
      ⟨G1, Gp, Ch, G, hctx, hI'', (hCh.keep hC).keep fun e he o ho => ?_, hI, hB, hix, hDC, hV''⟩ ?_
    · rw [cbase_add]
      exact hfk _ (by simp only [cfg_fs, cfgE] at *; omega) (.inl (by simp only [cfgE] at *; omega))
    · simp only [I3.regs, RegsAre]
      exact ⟨(hrk _).trans ((hkr 9 (by simp)).trans r9), (hrk _).trans ((hkr 18 (by simp)).trans r18),
        (hrk _).trans ((hkr 19 (by simp)).trans r19), (hrk _).trans ((hkr 20 (by simp)).trans r20),
        (hrk _).trans ((hkr 21 (by simp)).trans r21), (hrk _).trans ((hkr 22 (by simp)).trans r22),
        (hrk _).trans ((hkr 25 (by simp)).trans r25), (hrk _).trans ((hkr 26 (by simp)).trans r26),
        (hrk _).trans ((hkr 27 (by simp)).trans r27), trivial⟩
  · simp only [I3.bud, bF, bI0, psi, Callee.memcpy]
    rw [slS_of hS'' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hS'' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hS'' (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hS'' (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hS'' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) ((hrk _).trans ((hkr 19 (by simp)).trans r19)),
      rN_of (r := 21) ((hrk _).trans ((hkr 21 (by simp)).trans r21)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    omega

/-! ## `B10553+0x446c` → the roll of block `ix` past a full B block (`B10553+0x5180`) -/

theorem B10553.leaf_446c_1 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (x 7) := slot_init hsl (by simp [I3.slots])
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (x 8) := slot_init hsl (by simp [I3.slots])
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xK m x - 1) := slot_init hsl (by simp [ipSlots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide),
    bne_iff_ne, ne_eq] at c1
  simp only [I3.env, SBool.eval, s200, s208, bne_iff_ne, ne_eq] at c2
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s200, s208, s288] at c3
  have hlt := res_ne (by rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl]; exact h10) c1
  have hxe : xe m x = (xP m x).e := rfl
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hb78 : x 7 = x 6 ∧ x 7 < x 8 ∧ x 8 ≤ xe m x := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : x 7 ≠ x 8 := fun h => c2 (by rw [h])
      omega
    · exact absurd (by rw [h1]) c2
  rw [w_sub (by omega) (by omega)] at c3
  have hKd := ult_w (by omega) (by omega) c3
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .c050) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' [(6, w (xK m x - 1)), (7, w (xK m x)), (9, ptr m + w 0), (10, ip m (xbs m x)),
      (13, w 0), (18, w (2 ^ 64 - 104)), (19, w (xla m x)), (21, w (xe m x)), (22, w (x 6)), (24, w (x 9)),
      (25, pm m), (27, w 104), (28, ip m (x 7)), (29, w (x 8)), (30, w (xla m x + xll m x)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨?_, ?_, reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_, trivial⟩
    all_goals rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
    · exact s288
    · exact slot_init hsl (by simp [ipSlots])
    · show (Sym.bin .add (.var 9) (.var 20)).eval _ = _
      simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 9 (by decide), v 20 (by decide), r9, r20, add_w_add]
      show ptr m + w _ = ptr m + w _
      congr 2; omega
    · rfl
    · exact slot_init hsl (by simp [I3.slots])
    · exact slot_init hsl (by simp [I3.slots])
    · exact slot_init hsl (by simp [I3.slots])
    · exact s208
    · exact slot_init hsl (by simp [I3.slots])
    · exact s200
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .c050 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hb78.2.1, .inr hlt, rfl,
      show xK m x ≤ x 8 - x 7 by omega, show 0 < xK m x by omega, (bswapG_zero G _ _).symm⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      sN_of hsl' (o := 344) (v := w (xbs m x)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 7) (regsAre_get hR' (v := w (xK m x)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    have hKi : xK m x = iK m (x 1) (x 0) (x 3) := rfl
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show xK m x < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show x 7 < 2 ^ 64 by omega), w_toNat (show x 8 < 2 ^ 64 by omega)]
    have hne : (x 7 != x 8) = true := by simp only [bne_iff_ne, ne_eq]; omega
    have h00 : (w 0).toNat = 0 := rfl
    simp only [hne, ↓reduceIte, h00]
    omega

/-! ## `B10553+0x446c` → the uneven last B block's rotation, first reversal (`B10553+0x5028`) -/

theorem B10553.leaf_446c_4 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (x 7) := slot_init hsl (by simp [I3.slots])
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (x 8) := slot_init hsl (by simp [I3.slots])
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xK m x - 1) := slot_init hsl (by simp [ipSlots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c4 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide),
    bne_iff_ne, ne_eq] at c1
  simp only [I3.env, SBool.eval, s200, s208, bne_iff_ne, ne_eq] at c2
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s200, s208, s288] at c3
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_lit, s200, s344, bne_iff_ne, ne_eq] at c4
  have hlt := res_ne (by rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl]; exact h10) c1
  have hxe : xe m x = (xP m x).e := rfl
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hb78 : x 7 = x 6 ∧ x 7 < x 8 ∧ x 8 ≤ xe m x := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : x 7 ≠ x 8 := fun h => c2 (by rw [h])
      omega
    · exact absurd (by rw [h1]) c2
  rw [w_sub (by omega) (by omega)] at c3
  have hKd := nult_w (by omega) (by omega) c3
  rw [w_sub (by omega) (by omega), w_shr1 (by omega)] at c4
  have hL : (x 7 - xbs m x) / 2 ≠ 0 := fun h => c4 (by rw [h])
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bef8) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)),
      (12, w (x 7 - xbs m x)), (13, w ((x 7 - xbs m x) / 2)), (14, w 0), (18, w (2 ^ 64 - 104)),
      (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104),
      (29, w (x 8)), (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, trivial⟩
    all_goals
      rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
      simp only [SState.reg, reduceIte, Nat.reduceEqDiff, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 9 (by decide), v 20 (by decide),
        r9, r20, s200, s208, s344]
    · rw [add_w_add]
      show ptr m + w _ = ptr m + w _
      congr 2; omega
    · exact w_sub (by omega) (by omega)
    · exact w_sub (by omega) (by omega)
    · rw [w_sub (by omega) (by omega), w_shr1 (by omega)]
    · exact slot_init hsl (by simp [I3.slots])
    · exact slot_init hsl (by simp [I3.slots])
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .bef8 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hb78.2.1, .inr hlt, rfl,
      show x 8 - x 7 < xK m x by omega, show 0 < (x 7 - xbs m x) / 2 by omega, (revG_zero G _ _).symm⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 12) (regsAre_get hR' (v := w (x 7 - xbs m x)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w ((x 7 - xbs m x) / 2)) (by simp)),
      rN_of (r := 14) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 7 - xbs m x < 2 ^ 64 by omega), w_toNat (show (x 7 - xbs m x) / 2 < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show x 7 < 2 ^ 64 by omega), w_toNat (show x 8 < 2 ^ 64 by omega)]
    have hne : (x 7 != x 8) = true := by simp only [bne_iff_ne, ne_eq]; omega
    have h00 : (w 0).toNat = 0 := rfl
    simp only [hne, ↓reduceIte, h00, Bool.false_eq_true]
    omega

/-! ## `B10553+0x446c` → the uneven rotation, second reversal (`B10553+0x5084`) -/

theorem B10553.leaf_446c_3 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (x 7) := slot_init hsl (by simp [I3.slots])
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (x 8) := slot_init hsl (by simp [I3.slots])
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xK m x - 1) := slot_init hsl (by simp [ipSlots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c4 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have c5 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide),
    bne_iff_ne, ne_eq] at c1
  simp only [I3.env, SBool.eval, s200, s208, bne_iff_ne, ne_eq] at c2
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s200, s208, s288] at c3
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_lit, s200, s344, beq_iff_eq] at c4
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_lit, s200, s208, s344, bne_iff_ne,
    ne_eq] at c5
  have hlt := res_ne (by rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl]; exact h10) c1
  have hxe : xe m x = (xP m x).e := rfl
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hb78 : x 7 = x 6 ∧ x 7 < x 8 ∧ x 8 ≤ xe m x := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : x 7 ≠ x 8 := fun h => c2 (by rw [h])
      omega
    · exact absurd (by rw [h1]) c2
  rw [w_sub (by omega) (by omega)] at c3
  have hKd := nult_w (by omega) (by omega) c3
  rw [w_sub (by omega) (by omega), w_shr1 (by omega)] at c4
  have hL0 : (x 7 - xbs m x) / 2 = 0 := by
    have := congrArg BitVec.toNat c4
    rw [w_toNat (by omega)] at this; exact this
  rw [w_sub (a := x 8) (b := xbs m x) (by omega) (by omega), w_sub (a := x 7) (b := xbs m x) (by omega) (by omega),
    w_sub (a := x 8 - xbs m x) (b := x 7 - xbs m x) (by omega) (by omega), w_shr1 (by omega)] at c5
  have hd2 : (x 8 - xbs m x - (x 7 - xbs m x)) / 2 ≠ 0 := fun h => c5 (by rw [h])
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bf54) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)),
      (12, w (104 * x 8)), (13, w (x 8 - xbs m x)), (14, w ((x 8 - x 7) / 2)), (15, w 0),
      (16, ip m (x 8 - 1 - 0)), (18, w (2 ^ 64 - 104)),
      (19, w (xla m x)), (20, ip m (x 7)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104),
      (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_, ?_, ?_, by
        rw [ZesuExec.Fn.Rotate.reg_at hm 16 (by decide)]
        show (Sym.bin .add (.var 25) (.bin .mul (.init 0 208 8) (.var 27))).eval _ = _
        simp only [Sym.eval_bin, BinOp.eval, Sym.eval_var, v 25 (by decide), r25, v 27 (by decide), r27, s208]
        rw [pm_ip (x := x 8) (by omega), Nat.sub_zero],
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, trivial⟩
    all_goals
      rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
      simp only [SState.reg, reduceIte, Nat.reduceEqDiff, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 9 (by decide), v 20 (by decide),
        v 27 (by decide), r9, r20, r27, s200, s208, s344]
    all_goals first
      | exact slot_init hsl (by simp [I3.slots])
      | (rw [add_w_add]; show ptr m + w _ = ptr m + w _; congr 2; omega)
      | (rw [w_sub (by omega) (by omega)]; done)
      | (rw [w_mul, Nat.mul_comm])
      | (rw [w_sub (a := x 8) (b := xbs m x) (by omega) (by omega),
          w_sub (a := x 7) (b := xbs m x) (by omega) (by omega),
          w_sub (a := x 8 - xbs m x) (b := x 7 - xbs m x) (by omega) (by omega), w_shr1 (by omega)]
         congr 2; omega)
      | rfl
  have hP' : I3.P m m' (vars16 fun j => if j = 12 then 0 else x j) .bf54 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hb78.2.1, .inr hlt, rfl,
      show x 8 - x 7 < xK m x by omega, show 0 < (x 8 - x 7) / 2 by omega,
      by show G = revG (revG G (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) 0
         rw [hL0, revG_zero, revG_zero]⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 fun j => if j = 12 then 0 else x j) (vars16_tail _) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w (x 8 - xbs m x)) (by simp)),
      rN_of (r := 14) (regsAre_get hR' (v := w ((x 8 - x 7) / 2)) (by simp)),
      rN_of (r := 15) (regsAre_get hR' (v := w 0) (by simp)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 8 - xbs m x < 2 ^ 64 by omega), w_toNat (show (x 8 - x 7) / 2 < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show x 7 < 2 ^ 64 by omega), w_toNat (show x 8 < 2 ^ 64 by omega)]
    have hne : (x 7 != x 8) = true := by simp only [bne_iff_ne, ne_eq]; omega
    have h00 : (w 0).toNat = 0 := rfl
    simp only [hne, ↓reduceIte, h00, Bool.false_eq_true]
    omega

/-! ## `B10553+0x446c` → the uneven rotation, both reversals empty (`B10553+0x50c0`) -/

theorem B10553.leaf_446c_2 : LeafGoal B10553.plan B10553.plan.cuts[392]! (B10553.plan.leaves addr% B10553 + 0x446c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hR⟩ := i3F_A hA
  simp only [I3.P] at hP
  have hb := xr_bounds hpre hlv hip hP
  have v : ∀ i < 32, (envF cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) := envF_vars cfg m mh
  have q := hR
  simp only [I3.regs, RegsAre] at q
  obtain ⟨r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, -⟩ := q
  obtain ⟨G1, Gp, Ch, G, hctx, hG, hCh, hI, hB, hix, h5, h10⟩ := hP
  have s200 : (Sym.init 0 200 8).eval (envF cfg m mh) = w (x 7) := slot_init hsl (by simp [I3.slots])
  have s208 : (Sym.init 0 208 8).eval (envF cfg m mh) = w (x 8) := slot_init hsl (by simp [I3.slots])
  have s288 : (Sym.init 0 288 8).eval (envF cfg m mh) = w (xK m x - 1) := slot_init hsl (by simp [ipSlots])
  have s344 : (Sym.init 0 344 8).eval (envF cfg m mh) = w (xbs m x) := slot_init hsl (by simp [I3.slots])
  have c1 := hc _ List.mem_cons_self
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have c4 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have c5 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_var, Sym.eval_lit, v 10 (by decide),
    bne_iff_ne, ne_eq] at c1
  simp only [I3.env, SBool.eval, s200, s208, bne_iff_ne, ne_eq] at c2
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, s200, s208, s288] at c3
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_lit, s200, s344, beq_iff_eq] at c4
  simp only [I3.env, SBool.eval, Sym.eval_bin, BinOp.eval, Sym.eval_lit, s200, s208, s344, beq_iff_eq] at c5
  have hlt := res_ne (by rw [show mh.reg (Fin.ofNat 32 10) = mh.reg 10 from rfl]; exact h10) c1
  have hxe : xe m x = (xP m x).e := rfl
  have hKle : xK m x ≤ (xn m x - x 9) * xK m x := Nat.le_mul_of_pos_left _ (by omega)
  have hb78 : x 7 = x 6 ∧ x 7 < x 8 ∧ x 8 ≤ xe m x := by
    rcases hB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : x 7 ≠ x 8 := fun h => c2 (by rw [h])
      omega
    · exact absurd (by rw [h1]) c2
  rw [w_sub (by omega) (by omega)] at c3
  have hKd := nult_w (by omega) (by omega) c3
  rw [w_sub (by omega) (by omega), w_shr1 (by omega)] at c4
  have hL0 : (x 7 - xbs m x) / 2 = 0 := by
    have := congrArg BitVec.toNat c4
    rw [w_toNat (by omega)] at this; exact this
  rw [w_sub (a := x 8) (b := xbs m x) (by omega) (by omega), w_sub (a := x 7) (b := xbs m x) (by omega) (by omega),
    w_sub (a := x 8 - xbs m x) (b := x 7 - xbs m x) (by omega) (by omega), w_shr1 (by omega)] at c5
  have hd0 : (x 8 - x 7) / 2 = 0 := by
    have := congrArg BitVec.toNat c5
    rw [w_toNat (by omega)] at this
    rw [show x 8 - x 7 = x 8 - xbs m x - (x 7 - xbs m x) by omega]; exact this
  have h04 : ¬ (x 9 = 0 ∧ x 4 = 0) := fun h => by omega
  have e1 : xlb1 m x = xbs m x := if_neg h04
  refine ⟨by simp, by dsimp only; simp only [I3.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hm : Match (envF cfg m mh) _ m' := hm'
  have hso' : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m' := hso
  have hst := stepF_net hpre hcom hm hso' ⟨rfl, by decide, rfl, rfl⟩
  have hC := cache_keep hm (by decide) (by rfl) hcom hpre (Nat.le_refl 512)
  have hsl' : SlotsAre m' (frame cfg m)
      (ipSlots m (x 0) (x 1) (x 3) ++ ipPull m (x 0) (x 1) (x 3) ++ I3.slots m x .bf90) := by
    refine SlotsAre.append (slotsAre_keep hm (by decide) (by rfl) hsl.left) ?_
    simp only [I3.slots, SlotsAre]
    exact ⟨slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl,
      slot_keep1 hm (by decide) hsl (by simp [I3.slots]) rfl, trivial⟩
  have hR' : RegsAre m' [(9, ptr m + w 0), (10, ip m (xbs m x)), (11, w (x 8 - x 7)),
      (12, w (104 * x 8)), (13, w (x 8 - xbs m x)), (18, w (2 ^ 64 - 104)),
      (19, w (xla m x)), (22, w (xbs m x)), (24, w (x 9)), (25, pm m), (27, w 104),
      (30, w (x 6)), (31, w (x 7))] := by
    simp only [RegsAre]
    refine ⟨reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, ?_, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl,
      reg_keep1 hm hR (by simp [I3.regs]) (by decide) rfl, ?_, ?_, trivial⟩
    all_goals
      rw [ZesuExec.Fn.Rotate.reg_at hm _ (by decide)]
      simp only [SState.reg, reduceIte, Nat.reduceEqDiff, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Sym.eval_bin, BinOp.eval, Sym.eval_var, v 9 (by decide), v 20 (by decide),
        v 27 (by decide), r9, r20, r27, s200, s208, s344]
    all_goals first
      | exact slot_init hsl (by simp [I3.slots])
      | (rw [add_w_add]; show ptr m + w _ = ptr m + w _; congr 2; omega)
      | (rw [w_sub (by omega) (by omega)]; done)
      | (rw [w_mul, Nat.mul_comm])
      | rfl
  have hP' : I3.P m m' x .bf90 :=
    ⟨G1, Gp, Ch, G, Ch, G, hctx, hG.keep hst.2, hCh.keep hC, hI, hB, hix, hb78.2.1, .inr hlt, rfl,
      show x 8 - x 7 < xK m x by omega,
      by show G = revG (revG G (xbs m x) (x 7 - xbs m x) ((x 7 - xbs m x) / 2)) (x 7) (x 8 - x 7) ((x 8 - x 7) / 2)
         rw [hL0, hd0, revG_zero, revG_zero]⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact i3F_of (vars16 x) (vars16_tail x) hpre he hst.1 hlv hip hsl' hP' hR'
  · simp only [I3.bud, bF, bI0, psi]
    rw [slS_of hsl' (v := w (lS m (x 1) (x 0))) (by simp [ipSlots]),
      slS_of hsl (v := w (lS m (x 1) (x 0))) (by simp [ipSlots])]
    simp only [sN_of hsl' (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 192) (v := w (pe m (x 1) (x 0) (x 2))) (by simp [I3.slots]),
      sN_of hsl (o := 200) (v := w (x 7)) (by simp [I3.slots]),
      sN_of hsl (o := 208) (v := w (x 8)) (by simp [I3.slots]),
      rN_of (r := 19) (regsAre_get hR' (v := w (xla m x)) (by simp)),
      rN_of (r := 22) (regsAre_get hR' (v := w (xbs m x)) (by simp)),
      rN_of (r := 11) (regsAre_get hR' (v := w (x 8 - x 7)) (by simp)),
      rN_of (r := 13) (regsAre_get hR' (v := w (x 8 - xbs m x)) (by simp)),
      rN_of (r := 19) r19, rN_of (r := 21) r21, rN_of (r := 26) r26, e1]
    have hpe : xe m x = pe m (x 1) (x 0) (x 2) := rfl
    have hla : xbs m x = xla m x + xll m x + x 4 := rfl
    simp only [w_toNat (show pe m (x 1) (x 0) (x 2) < 2 ^ 64 by omega),
      w_toNat (show xbs m x < 2 ^ 64 by omega), w_toNat (show x 8 - x 7 < 2 ^ 64 by omega),
      w_toNat (show x 8 - xbs m x < 2 ^ 64 by omega),
      w_toNat (show xla m x < 2 ^ 64 by omega), w_toNat (show x 5 < 2 ^ 64 by omega),
      w_toNat (show x 7 < 2 ^ 64 by omega), w_toNat (show x 8 < 2 ^ 64 by omega)]
    have hne : (x 7 != x 8) = true := by simp only [bne_iff_ne, ne_eq]; omega
    simp only [hne, ↓reduceIte, Bool.false_eq_true]
    omega

end ZesuExec.Fn.SortBlock.C10553
