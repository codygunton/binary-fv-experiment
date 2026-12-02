import ZesuExec.Fn.BaDetect.Proof

/-!
# `detectAndRecord`: helpers for the leaf proofs

`eval_init_frm`: a read of the cut's frame (region 0) is `rd` of the machine at the cut.
`mem_keep`: a leaf that writes no memory ends with the cut's memory. `frame_keep`: `leaf_frame`
for a cut whose state is `SF`. `leaf_regs`: the register facts of `match_regs` in normal form.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap
variable {img : Image}

theorem eval_init_frm (σ : Sig img) (m : Machine) (rs : List (Word × Nat)) (off n : Nat) :
    (Sym.init 0 off n).eval (entryEnv m (frm σ :: rs)) = rd m σ.fb off n := rfl

/-- A leaf without stores ends with the cut's memory. -/
theorem mem_keep {env : Env} {S S' : SState} {m m' : Machine} (hm : Match env S m)
    (hm' : Match env S' m') (hS : S.mem = []) (hS' : S'.mem = [])
    (hl : S.regions.length ≤ S'.regions.length) (hso : SameOutside (InWritable env S) m m') :
    m'.mem = m.mem := funext fun a => by
  by_cases h : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
    have hr : r < S.regions.length := (List.getElem?_eq_some_iff.mp hR).1
    exact mem_uncovered hm hm' hS hr (by omega) hj (by simp [hS'])
  · exact hso a h

/-- `ctx`, saved at frame offset `0x140`. -/
theorem ctx_rd {σ : Sig img} {m : Machine} (hC : Core σ m) : rd m σ.fb 0x140 8 = σ.ctx :=
  rd_frame hC.2.2.2.2.2.2.2.2.2.2.2.1

theorem cap_le {l : Lay} {m : Machine} {h : Word} (hw : WfB l m h) (hne : mdp m h ≠ 0) :
    cap m h ≤ 2 ^ 31 := by
  obtain ⟨k, -, hk, he⟩ := (hw.2.2 hne).1
  rw [he]; exact Nat.pow_le_pow_right (by omega) hk

theorem cap_ge {l : Lay} {m : Machine} {h : Word} (hw : WfB l m h) (hne : mdp m h ≠ 0) :
    8 ≤ cap m h := by
  obtain ⟨k, hk, -, he⟩ := (hw.2.2 hne).1
  rw [he]; exact Nat.pow_le_pow_right (n := 2) (by omega) hk

/-- The executor's zero-extension of the low 32 bits. -/
theorem zext32 (x : Word) (h : x.toNat < 2 ^ 32) :
    x <<< ((32#64).toNat % 64) >>> ((32#64).toNat % 64) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  omega

theorem w_toNat (x : Word) : w x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

theorem ecap_le {σ : Sig img} (hpre : Pre σ) (h : σ.emd ≠ 0) : σ.ecap ≤ 2 ^ 31 :=
  cap_le hpre.2.2.2.2.2.2.2.2.2.2.1.1 h

/-- Account `j`'s storage map is well formed. -/
theorem sto_wf {σ : Sig img} {m : Machine} {j : Nat} (hpre : Pre σ) (ha : Acc σ m j) :
    Wf storLay σ.m (σ.sh j) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.1 ha.1 j ha.2.1 ha.2.2.1

theorem acc_ix {σ : Sig img} {m : Machine} {j : Nat} (hpre : Pre σ) (ha : Acc σ m j) :
    ix m = j + 1 := by
  have := ecap_le hpre ha.1
  have := ha.2.1
  simp only [ix, ha.2.2.2, BitVec.toNat_ofNat]; omega

theorem scap_le {σ : Sig img} {m : Machine} {j : Nat} (hpre : Pre σ) (ha : Acc σ m j)
    (h : smd σ j ≠ 0) : scap σ j ≤ 2 ^ 31 :=
  cap_le (sto_wf hpre ha).1 h

/-- Account `j`'s storage map without metadata is empty. -/
theorem sto_size0 {σ : Sig img} {m : Machine} {j : Nat} (hpre : Pre σ) (ha : Acc σ m j)
    (h : smd σ j = 0) : size σ.m (σ.sh j) = 0 :=
  ((sto_wf hpre ha).2.1 h).1

/-- A read of region `r` of a cut's `entryEnv` is `rd` at the region's base. -/
theorem eval_init (m : Machine) (rs : List (Word × Nat)) (r off n : Nat) :
    (Sym.init r off n).eval (entryEnv m rs) = rd m (rs.getD r (0, 0)).1 off n := rfl

theorem eval_init_sv (m : Machine) (rs : List (Word × Nat)) (F : Nat) (f : Nat → Word)
    (r off n : Nat) :
    (Sym.init r off n).eval ((entryEnv m rs).setVars F f) = rd m (rs.getD r (0, 0)).1 off n := rfl

theorem eval_initx_sv (m : Machine) (rs : List (Word × Nat)) (F : Nat) (f : Nat → Word)
    (r off : Nat) (idx : Sym) (sc n : Nat) :
    (Sym.initx r off idx sc n).eval ((entryEnv m rs).setVars F f) =
      rd m (rs.getD r (0, 0)).1 (off + sc * (idx.eval ((entryEnv m rs).setVars F f)).toNat) n :=
  rfl

theorem sext_slt_zero : ∀ b : Byte,
    (b.signExtend 64).slt (BitVec.ofNat 64 0) = decide (128 ≤ b.toNat) := by
  decide

/-- A metadata byte read as a signed byte is negative exactly when the slot is used. -/
theorem sext8_rd (m : Machine) (b : Word) (off : Nat) :
    (((rd m b off 1).setWidth 8).signExtend 64).slt (BitVec.ofNat 64 0) =
      decide (128 ≤ (rd m b off 1).toNat) := by
  have : rd m b off 1 = ((m.mem (b + w off)).getD 0).setWidth 64 := by
    simp [rd, byteList, ofBytesLE]
  rw [this]
  have h8 : (((m.mem (b + w off)).getD 0).setWidth 64).setWidth 8 = (m.mem (b + w off)).getD 0 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h8, sext_slt_zero]
  have := ((m.mem (b + w off)).getD 0).isLt
  simp only [BitVec.toNat_setWidth, decide_eq_decide]
  omega

/-- Only region 0 (the frame) is writable. -/
theorem wr_only0 {rs : List Region} (hrs : rs.all (·.writable == false) = true) :
    ∀ r R, (frameR :: rs)[r]? = some R → R.writable = true → r = 0 := by
  intro r R h hw
  rcases r with _ | r
  · rfl
  · simp only [List.getElem?_cons_succ] at h
    have := List.all_eq_true.mp hrs R (List.mem_of_getElem? h)
    simp [hw] at this

theorem rd_keep {m m' : Machine} (h : m'.mem = m.mem) (b : Word) (off n : Nat) :
    rd m' b off n = rd m b off n := by
  unfold rd; rw [h]

/-! ## Regions of a cut's state -/

theorem disj_of {a b : Word} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (h : ∀ x, InRange a n x → ¬ InRange b k x) : Disjoint (a, n) (b, k) := by
  simp only [Disjoint]
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · by_cases h1 : a.toNat + n ≤ b.toNat
    · exact .inl h1
    · exact absurd ⟨Nat.le_refl _, by omega⟩ (h b ⟨hab, by omega⟩)
  · by_cases h1 : b.toNat + k ≤ a.toNat
    · exact .inr h1
    · exact absurd ⟨hab, by omega⟩ (h a ⟨Nat.le_refl _, by omega⟩)

/-- A region of `evm_state`'s memory is apart from the frame. -/
theorem frame_disj {σ : Sig img} (hpre : Pre σ) {b : Word} {k : Nat} (hk : 0 < k)
    (h : ∀ x, InRange b k x → E σ x) : Disjoint (σ.fb, frameN) (b, k) :=
  disj_of (by simp [frameN]) hk fun x hx hb =>
    (hpre.2.2.2.2.2.2.2.2.2.1 x (frame_stackR hpre hx)).2 (h x hb)

theorem ram_readable {b : Word} {n : Nat} (h : RamRange b n) : readable b.toNat n = true := by
  simp only [RamRange] at h
  simp only [readable, inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr ⟨h.1, h.2⟩

/-- Bytes of `evm_state` the entry machine has are present. -/
theorem E_present {σ : Sig img} {m : Machine} (hc : Core σ m) {b : Word} {k : Nat}
    (hE : ∀ j < k, E σ (b + w j)) (hp : Present σ.m b k) : ∀ j < k, (m.mem (b + w j)).isSome :=
  fun j hj => by rw [E_same hc (hE j hj)]; exact hp j hj

theorem hdr_E {σ : Sig img} {x : Word} (h : InRange σ.H 16 x) : E σ x := .inl h

theorem hdr_ram {σ : Sig img} (hpre : Pre σ) : RamRange σ.H 16 :=
  hpre.2.2.2.2.2.2.2.2.2.2.1.1.1

theorem H_ctx (σ : Sig img) : σ.H + BitVec.ofInt 64 (-0x328) = σ.ctx := by
  have hz : (w 0x328 : Word) + BitVec.ofInt 64 (-0x328) = 0 := by decide
  simp only [Sig.H, BitVec.add_assoc, hz]
  exact BitVec.add_zero _

/-- A read of `evm_state`'s header is the entry machine's. -/
theorem hdr_rd {σ : Sig img} {m : Machine} (hc : Core σ m) {off n : Nat} (h : off + n ≤ 16) :
    rd m σ.H off n = rd σ.m σ.H off n := by
  have hr := hdr_ram hc.1
  simp only [RamRange, Layout.ramHi] at hr
  exact rd_E hc fun t ht => hdr_E (inRange_ofNat (by omega) (by omega))

/-- `evm_state`'s header region is in place at a cut with `Core`. -/
theorem ctx_ok {σ : Sig img} {m : Machine} (hc : Core σ m) :
    RegionOk ((σ.H, 16), ctxR) ∧ Disjoint (σ.fb, frameN) (σ.H, 16) ∧
      ∀ j < 16, (m.mem (σ.H + w j)).isSome := by
  have hpre := hc.1
  have hr := hdr_ram hpre
  refine ⟨⟨fun s hs => by simp [ctxR] at hs; exact hs, by simp [ctxR, Nat.mod_one], ?_⟩,
    frame_disj hpre (by omega) fun x hx => hdr_E hx, E_present hc (fun j hj => hdr_E ?_)
      hpre.2.2.2.2.2.2.2.2.2.2.1.1.2.1⟩
  · simp only [ctxR, Bool.false_eq_true, if_false]; exact ram_readable hr
  · simp only [RamRange, Layout.ramHi] at hr
    exact inRange_ofNat (by omega) hj

/-- The head of a map's block (block header and metadata) in `evm_state` is in place at a cut
with `Core`, and reads there are the entry machine's. -/
theorem head_ok {σ : Sig img} {m : Machine} {l : Lay} {h : Word} (hc : Core σ m) (hl : l.Ok)
    (h8 : l.maxAl % 8 = 0) (hw : WfB l σ.m h) (hne : mdp σ.m h ≠ 0)
    (hE : ∀ a, InBlock l σ.m h a → E σ a) :
    RegionOk ((blk σ.m h, 24 + cap σ.m h), headR) ∧
      Disjoint (σ.fb, frameN) (blk σ.m h, 24 + cap σ.m h) ∧
      Disjoint (h, 16) (blk σ.m h, 24 + cap σ.m h) ∧
      (∀ j < 24 + cap σ.m h, (m.mem (blk σ.m h + w j)).isSome) ∧
      ∀ off n, off + n ≤ 24 + cap σ.m h → rd m (blk σ.m h) off n = rd σ.m (blk σ.m h) off n := by
  obtain ⟨-, hal, hram, hpres, hdisj, -⟩ := hw.2.2 hne
  have ht := (hl (cap σ.m h)).1
  simp only [RamRange, Layout.ramHi] at hram
  have hin : ∀ j < 24 + cap σ.m h, E σ (blk σ.m h + w j) := fun j hj =>
    hE _ ⟨hne, inRange_ofNat (by omega) (by omega)⟩
  refine ⟨⟨fun s hs => by simp [headR] at hs, ?_, ?_⟩, frame_disj hc.1 (by omega) fun x hx =>
    hE x ⟨hne, by simp only [InRange] at hx ⊢; omega⟩, ?_,
    E_present hc hin fun j hj => hpres j (by omega),
    fun off n hn => rd_E hc fun t ht => hin _ (by omega)⟩
  · simp only [headR]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h8)
      (Nat.dvd_of_mod_eq_zero hal))
  · simp only [headR, Bool.false_eq_true, if_false]
    exact ram_readable ⟨hram.1, by simp only [Layout.ramHi]; omega⟩
  · simp only [Disjoint, HashMap.block] at hdisj ⊢; omega

/-- Account `j`'s storage block head. -/
theorem sto_head {σ : Sig img} {m : Machine} {j : Nat} (hc : Core σ m) (ha : Acc σ m j)
    (hne : smd σ j ≠ 0) :
    RegionOk ((blk σ.m (σ.sh j), 24 + scap σ j), headR) ∧
      Disjoint (σ.fb, frameN) (blk σ.m (σ.sh j), 24 + scap σ j) ∧
      Disjoint (σ.sh j, 16) (blk σ.m (σ.sh j), 24 + scap σ j) ∧
      (∀ i < 24 + scap σ j, (m.mem (blk σ.m (σ.sh j) + w i)).isSome) ∧
      ∀ off n, off + n ≤ 24 + scap σ j →
        rd m (blk σ.m (σ.sh j)) off n = rd σ.m (blk σ.m (σ.sh j)) off n :=
  head_ok hc storLay_ok (by decide) (sto_wf hc.1 ha).1 hne fun a hb =>
    .inr (.inr ⟨ha.1, j, ha.2.1, ha.2.2.1, hb⟩)

/-- The start state of a cut over the frame and one more read-only region. -/
theorem cutHead {σ : Sig img} {m : Machine} (hc : Core σ m) {b : Word} {k : Nat} {R : Region}
    (hok : RegionOk ((b, k), R)) (hd : Disjoint (σ.fb, frameN) (b, k))
    (hp : ∀ j < k, (m.mem (b + w j)).isSome) {l : List (Nat × Sym)}
    (hl : ∀ p ∈ l, p.2.eval (entryEnv m [frm σ, (b, k)]) = m.reg (Fin.ofNat 32 p.1)) :
    Env.WF (entryEnv m [frm σ, (b, k)]) (entryState (ovL (fr ++ l)) [frameR, R] []) ∧
      Match (entryEnv m [frm σ, (b, k)]) (entryState (ovL (fr ++ l)) [frameR, R] []) m := by
  refine ⟨entry_wf [((σ.fb, frameN), frameR), ((b, k), R)]
    (by simpa using ⟨frame_regionOk hc.1, hok⟩) (by simpa using hd), entry_match ?_ ?_ (by simp)⟩
  · refine hov_of ?_
    have he := frm_eval (regs := [(b, k)]) hc
    simp only [fr, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
    exact ⟨he.1, he.2, hl⟩
  · intro r j hr hj
    simp at hr
    rcases r with _ | _ | r
    · simp only [Env.size, Env.base, entryEnv, frm, List.getD_cons_zero] at hj ⊢
      exact frame_present hc j hj
    · simp only [Env.size, Env.base, entryEnv, List.getD_cons_succ, List.getD_cons_zero] at hj ⊢
      exact hp j hj
    · omega

theorem setVars_wf {env : Env} {S : SState} (hwf : Env.WF env S) (F : Nat) (f : Nat → Word) :
    Env.WF (env.setVars F f) S :=
  hwf.ext ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩ (by simpa [Env.setVars] using hwf.len)

/-- `entry_match` for an `entryEnv` with variables `F, F+1, …` set (`F ≥ 32`). -/
theorem entry_match_sv {m : Machine} {regs : List (Word × Nat)} {ov : Nat → Option Sym}
    {rs : List Region} {F : Nat} {f : Nat → Word} (hF : 32 ≤ F)
    (hov : ∀ i : Fin 32, i.val ≠ 0 → ∀ s, ov i.val = some s →
      s.eval ((entryEnv m regs).setVars F f) = m.reg i)
    (hpres : ∀ r j, r < rs.length → j < (entryEnv m regs).size r →
      (m.mem ((entryEnv m regs).base r + BitVec.ofNat 64 j)).isSome) :
    Match ((entryEnv m regs).setVars F f) (entryState ov rs []) m where
  regsLen := by simp [entryState]
  regs i := by
    rw [entryState_reg]
    split
    · next h0 => simp [Sym.eval, Machine.reg, h0]
    · next h0 =>
      cases h : ov i.val with
      | none =>
        have : ¬ F ≤ i.val := by have := i.isLt; omega
        simp [Sym.eval, Env.setVars, this, entryEnv_var]
      | some s => simpa using hov i h0 s h
  mem r j hr hj := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres r j hr hj)
    simp [memByte, entryState, Env.byte0, Env.base, entryEnv, Env.setVars] at hb ⊢
    simp [hb]
  known := by simp [entryState]

theorem Ri_succ {k : Nat} (h : k < 2 ^ 31) : Ri k = Ri (k + 1) + PS := by
  simp only [Ri]
  rw [show 2 ^ 31 - k = (2 ^ 31 - (k + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem Ri_ge (k : Nat) : 200 ≤ Ri k := by simp only [Ri]; omega

theorem PS_ge : 2 * hmBound + 200 ≤ PS := Nat.le_refl _

/-- `cutHead` for an `Env` that also sets variable 40 and up. -/
theorem cutHeadSV {σ : Sig img} {m : Machine} (hc : Core σ m) {b : Word} {k : Nat} {R : Region}
    (hok : RegionOk ((b, k), R)) (hd : Disjoint (σ.fb, frameN) (b, k))
    (hp : ∀ j < k, (m.mem (b + w j)).isSome) {l : List (Nat × Sym)} {f : Nat → Word}
    (hl : ∀ p ∈ l, p.2.eval ((entryEnv m [frm σ, (b, k)]).setVars 40 f) =
      m.reg (Fin.ofNat 32 p.1)) :
    Env.WF ((entryEnv m [frm σ, (b, k)]).setVars 40 f)
        (entryState (ovL (fr ++ l)) [frameR, R] []) ∧
      Match ((entryEnv m [frm σ, (b, k)]).setVars 40 f)
        (entryState (ovL (fr ++ l)) [frameR, R] []) m := by
  refine ⟨setVars_wf (entry_wf [((σ.fb, frameN), frameR), ((b, k), R)]
    (by simpa using ⟨frame_regionOk hc.1, hok⟩) (by simpa using hd)) 40 f,
    entry_match_sv (by omega) ?_ ?_⟩
  · refine hov_of ?_
    have he := frm_eval (regs := [(b, k)]) hc
    simp only [fr, List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp]
    exact ⟨he.1, he.2, hl⟩
  · intro r j hr hj
    simp at hr
    rcases r with _ | _ | r
    · simp only [Env.size, Env.base, entryEnv, frm, List.getD_cons_zero] at hj ⊢
      exact frame_present hc j hj
    · simp only [Env.size, Env.base, entryEnv, List.getD_cons_succ, List.getD_cons_zero] at hj ⊢
      exact hp j hj
    · omega

set_option hygiene false in
/-- `Core σ m' ∧ Heaped σ m' …` as `hC' hH'` at the end of a leaf of an `SF` cut (`hC`, `hH`,
`hm`, `hm'`, `hso` and the register facts `hm'_r2 … hm'_r21` in scope). -/
macro "frame_keep" : tactic => `(tactic|
  obtain ⟨hC', hH'⟩ := leaf_frame hC hH (by simp [Env.base, Env.setVars, entryEnv, frm])
    (by simp [Env.size, Env.setVars, entryEnv, frm]) (wr_only0 (by decide))
    rfl (by rfl) (by simp [SF, S12c, S110, S16c, S1a0, S25c, S2a4, S2d0, S300, S358, S3cc, S3f8,
      S418, S428, S458, entryState]) (by simp) hm hm' hso hm'_r2
    (by rw [hm'_r8]; exact BitVec.sub_add_cancel _ _) (by rw [hm'_r19]; exact hC.2.2.2.2.2.2.1)
    (by rw [hm'_r21]; exact hC.2.2.2.2.2.2.2.1))

set_option hygiene false in
/-- The register facts of `match_regs hm'` with the cut's frame reads as `rd`. -/
macro "leaf_regs" : tactic => `(tactic| (
  try simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, Sym.eval_ptr, Sym.eval_sext,
      eval_init_frm, eval_init, eval_init_sv, eval_initx_sv]
    at hm'_r1 hm'_r2 hm'_r8 hm'_r9 hm'_r10 hm'_r11 hm'_r12 hm'_r13 hm'_r14 hm'_r15 hm'_r16
      hm'_r17 hm'_r18 hm'_r19 hm'_r20 hm'_r21 hm'_r22 hm'_r23 hm'_r24 hm'_r25 hm'_r26 hm'_r27
  try simp only [Sym.eval, entryEnv_vars, Fin.reduceOfNat, Fin.isValue, BitVec.ofInt_ofNat,
      Env.base, entryEnv, frm, ctxHdr, List.getD_cons_zero, List.getD_cons_succ, BitVec.add_zero,
      BinOp.eval, Env.setVars, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self]
    at hm'_r1 hm'_r2 hm'_r8 hm'_r9 hm'_r10 hm'_r11 hm'_r12 hm'_r13 hm'_r14 hm'_r15 hm'_r16
      hm'_r17 hm'_r18 hm'_r19 hm'_r20 hm'_r21 hm'_r22 hm'_r23 hm'_r24 hm'_r25 hm'_r26 hm'_r27))

end ZesuExec.Fn.BaDetect
