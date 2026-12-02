import ZesuExec.Fn.F5.Lemmas

/-!
# Lemmas of the F5 proof: own writes, the regions of the runs, callee frames, bounds

The text of `Fn/F4/Lemmas.lean` (which F4 and F5 shared), generic in the image (programme plan
S38.5).
-/

namespace ZesuExec.Fn.F5
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn.ToOwned

section
variable {img : Image} {eb : Nat} {A : AllocContract img} {L : List (Word × Nat)}
  {items : List Byte} {m : Machine}

/-- F5's own writes: frame, result, header. -/
def Own (m : Machine) (a : Word) : Prop :=
  InRange (m.reg 2 - 96) 96 a ∨ InRange (m.reg 10) 24 a ∨ InRange (m.reg 11) 24 a

theorem Entry.regionAddr (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) {r j : Nat}
    (hr : r < 4) (hj : j < env.size r) :
    InRange (m.reg 2 - 96) 96 (env.base r + BitVec.ofNat 64 j) ∨
      InRange (m.reg 10) 24 (env.base r + BitVec.ofNat 64 j) ∨
      InRange (m.reg 11) 24 (env.base r + BitVec.ofNat 64 j) ∨
      InRange (m.reg 12) 16 (env.base r + BitVec.ofNat 64 j) := by
  have hsp := E.sp; have hr' := E.resRam; have hh := E.hdrRam; have ha := E.aoRam
  unfold Layout.ramLo Layout.ramHi at hsp; unfold RamRange Layout.ramHi at hr' hh ha
  have h96 := sp96 E
  rcases r with _ | _ | _ | _ | r
  · rw [he.size0] at hj; rw [he.base0]
    refine .inl ?_; simp only [InRange, h96]; rw [toNat_add_ofNat (by omega), h96]; omega
  · rw [he.size1] at hj; rw [he.base1]
    refine .inr (.inl ?_); simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
  · rw [he.size2] at hj; rw [he.base2]
    refine .inr (.inr (.inl ?_)); simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
  · rw [he.size3] at hj; rw [he.base3]
    refine .inr (.inr (.inr ?_)); simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
  · omega

/-- The writable regions of the runs are the frame, the result and the header. -/
theorem Entry.inWritable2 (E : Entry eb A L items m) {env : Env} {S : SState} (he : EnvOk m env)
    (hS : S.regions = [frameR, resultR, headerR, allocObjR]) {a : Word} (h : InWritable env S a) :
    Own m a := by
  obtain ⟨r, R, j, hR, hw, hj, rfl⟩ := h
  rw [hS] at hR
  have hsp := E.sp; have hr' := E.resRam; have hh := E.hdrRam
  unfold Layout.ramLo Layout.ramHi at hsp; unfold RamRange Layout.ramHi at hr' hh
  have h96 := sp96 E
  rcases r with _ | _ | _ | _ | r <;> simp at hR <;> subst hR
  · rw [he.size0] at hj; rw [he.base0]
    refine .inl ?_; simp only [InRange, h96]; rw [toNat_add_ofNat (by omega), h96]; omega
  · rw [he.size1] at hj; rw [he.base1]
    refine .inr (.inl ?_); simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
  · rw [he.size2] at hj; rw [he.base2]
    refine .inr (.inr ?_); simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
  · simp [allocObjR] at hw

theorem frame_sub_stack {a : Word} (E : Entry eb A L items m)
    (h : InRange (m.reg 2 - 96) 96 a) : InRange (m.reg 2 - 112) 112 a := by
  have h96 := sp96 E; have h112 := sp112 E
  simp only [InRange, h96, h112] at h ⊢; omega

theorem Entry.ownAllowed (E : Entry eb A L items m) {a : Word} (h : Own m a) : Allowed eb A L m a := by
  rcases h with h | h | h
  · exact .inr (.inr (.inl (frame_sub_stack E h)))
  · exact .inl h
  · exact .inr (.inl h)

theorem Entry.inWritable' (E : Entry eb A L items m) {env : Env} {S : SState} (he : EnvOk m env)
    (hS : S.regions = [frameR, resultR, headerR, allocObjR]) {a : Word} (h : InWritable env S a) :
    Allowed eb A L m a :=
  E.ownAllowed (E.inWritable2 he hS h)

theorem Entry.ownNotPriv (E : Entry eb A L items m) {a : Word} (h : Own m a) : ¬ A.Priv L a := by
  apply E.priv
  rcases h with h | h | h
  · exact .inr (.inr (.inr (.inl (frame_sub_stack E h))))
  · exact .inl h
  · exact .inr (.inl h)

theorem Entry.scratchNotOwn (E : Entry eb A L items m) {j : Nat} (hj : j < 8)
    (h : Own m (scratch + BitVec.ofNat 64 j)) : False := by
  have hs := scratch_toNat j hj
  have d1 := E.d_rx; have d2 := E.d_hx; have d3 := E.d_sx
  have h96 := sp96 E; have h112 := sp112 E
  simp only [Own, Apart, InRange, hs, h96, h112] at d1 d2 d3 h
  simp [scratch, Layout.extraParams] at d1 d2 d3 h
  omega

theorem Entry.oldNotOwn (E : Entry eb A L items m) (hc0 : 0 < (listCap m).toNat)
    {a : Word} (hin : InRange (listPtr m) ((listCap m).toNat * eb) a) (h : Own m a) : False := by
  obtain ⟨dr, dh, -, ds, -⟩ := E.dbuf hc0
  have h96 := sp96 E; have h112 := sp112 E
  simp only [Own, Apart, InRange, h96, h112] at dr dh ds hin h
  omega

/-- The callee frame below the function's frame avoids every region of the runs. -/
theorem Entry.calleeApart (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) :
    ∀ r j, r < 4 → j < env.size r → ¬ InRange (m.reg 2 - 112) 16 (env.base r + BitVec.ofNat 64 j) := by
  intro r j hr hj hin
  have d1 := E.d_rs; have d2 := E.d_hs; have d3 := E.d_as
  have h96 := sp96 E; have h112 := sp112 E; have := E.sp.1; unfold Layout.ramLo at this
  rcases E.regionAddr he hr hj with h | h | h | h <;>
    simp only [Apart, InRange, h96, h112] at d1 d2 d3 hin h <;> omega

/-- A region address is never the allocator's. -/
theorem Entry.regionNotPriv (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) {r j : Nat}
    (hr : r < 4) (hj : j < env.size r) : ¬ A.Priv L (env.base r + BitVec.ofNat 64 j) := by
  apply E.priv
  rcases E.regionAddr he hr hj with h | h | h | h
  · exact .inr (.inr (.inr (.inl (frame_sub_stack E h))))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- A region address is not in the old buffer. -/
theorem Entry.regionNotOld (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) {r j : Nat}
    (hc0 : 0 < (listCap m).toNat) (hr : r < 4) (hj : j < env.size r) :
    ¬ InRange (listPtr m) ((listCap m).toNat * eb) (env.base r + BitVec.ofNat 64 j) := by
  intro hin
  obtain ⟨dr, dh, da, ds, -⟩ := E.dbuf hc0
  have h96 := sp96 E; have h112 := sp112 E
  rcases E.regionAddr he hr hj with h | h | h | h <;>
    simp only [Apart, InRange, h96, h112] at dr dh da ds hin h <;> omega

theorem Entry.regionNotScratch (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) {r j : Nat}
    (hr : r < 4) (hj : j < env.size r) :
    ¬ InRange scratch 8 (env.base r + BitVec.ofNat 64 j) := by
  intro hin
  have d1 := E.d_rx; have d2 := E.d_hx; have d3 := E.d_ax; have d4 := E.d_sx
  have h96 := sp96 E; have h112 := sp112 E
  rcases E.regionAddr he hr hj with h | h | h | h <;>
    simp only [Apart, InRange, h96, h112, scratch, Layout.extraParams, BitVec.toNat_ofNat,
      Nat.reduceMod, Nat.reducePow] at d1 d2 d3 d4 hin h <;> omega

/-- The stack bytes a callee uses are present. -/
theorem Entry.calleeStack (E : Entry eb A L items m) {mk : Machine} (hp : Preserved m mk)
    (hsp : mk.reg 2 = m.reg 2 - 96) : StackOk mk 16 := by
  have hs := E.stack; have h96 := sp96 E
  unfold StackOk at hs ⊢
  rw [hsp, h96]
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  have := hp.1 _ (hs.2.2.2 j (by omega))
  rwa [show m.reg 2 - BitVec.ofNat 64 112 + BitVec.ofNat 64 j =
    m.reg 2 - 96 - BitVec.ofNat 64 16 + BitVec.ofNat 64 j by bv_omega] at this

theorem Entry.calleeFree (E : Entry eb A L items m) {mk : Machine} {L' : List (Word × Nat)}
    (hL : ∀ a, A.Priv L' a → A.Priv L a) (hsp : mk.reg 2 = m.reg 2 - 96) :
    CalleeFrameFree (A.Priv L') mk := by
  intro a ha hp
  apply E.priv a _ (hL a hp)
  refine .inr (.inr (.inr (.inl ?_)))
  have h96 := sp96 E; have h112 := sp112 E
  have : (mk.reg 2 - 16).toNat = (m.reg 2).toNat - 112 := by
    rw [hsp, BitVec.toNat_sub, h96]; have := E.sp.1; unfold Layout.ramLo at this; simp; omega
  simp only [InRange, this, h112] at ha ⊢; omega

theorem calleeAllowed {a : Word}
    (h : InRange (m.reg 2 - 112) 16 a) : Allowed eb A L m a :=
  .inr (.inr (.inl ⟨h.1, by have := h.2; omega⟩))

theorem Entry.itemsOld (E : Entry eb A L items m) {i : Nat} (hi : i < items.length) :
    0 < (listCap m).toNat ∧ InRange (listPtr m) ((listCap m).toNat * eb) (listPtr m + BitVec.ofNat 64 i) := by
  have hlen := E.itemsLen; have hnc := E.nc
  have hc : 0 < (listCap m).toNat := by
    rw [hlen] at hi
    rcases Nat.eq_zero_or_pos (listCap m).toNat with h | h
    · rw [show (listLen m).toNat = 0 by omega] at hi; simp at hi
    · exact h
  refine ⟨hc, ?_⟩
  have := (E.buf hc).1; unfold RamRange Layout.ramHi at this
  have h' : items.length ≤ (listCap m).toNat * eb := by
    rw [hlen]; exact Nat.mul_le_mul_right _ hnc
  simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega

/-- The old buffer is not the allocator's and not a callee frame. -/
theorem Entry.oldSafe (E : Entry eb A L items m) (hc : 0 < (listCap m).toNat) {x : Word}
    (hx : InRange (listPtr m) ((listCap m).toNat * eb) x) :
    ¬ A.Priv L x ∧ ¬ InRange (m.reg 2 - 112) 16 x := by
  refine ⟨fun hp => A.priv_not_live L x hp ⟨_, (E.buf hc).2, hx⟩, fun h => ?_⟩
  obtain ⟨-, -, -, ds, -⟩ := E.dbuf hc
  have h112 := sp112 E
  simp only [Apart, InRange, h112] at ds h hx; omega

/-- The scratch word is neither the allocator's nor a callee frame. -/
theorem Entry.scratchSafe (E : Entry eb A L items m) {j : Nat} (hj : j < 8) :
    ¬ A.Priv L (scratch + BitVec.ofNat 64 j) ∧
      ¬ InRange (m.reg 2 - 112) 16 (scratch + BitVec.ofNat 64 j) := by
  have hs := scratch_toNat j hj
  have hin : InRange scratch 8 (scratch + BitVec.ofNat 64 j) := by
    simp only [InRange]; rw [hs]; simp [scratch, Layout.extraParams]; omega
  refine ⟨E.priv _ (.inr (.inr (.inr (.inr hin)))), fun h => ?_⟩
  have d := E.d_sx; have h112 := sp112 E
  simp only [InRange] at h; rw [hs, h112] at h
  simp only [Apart, h112, scratch, Layout.extraParams, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow] at d h; omega

theorem Entry.capBound (E : Entry eb A L items m) : (listCap m).toNat * eb < 2 ^ 32 := by
  rcases Nat.eq_zero_or_pos (listCap m).toNat with h | h
  · rw [h]; simp
  · have := (E.buf h).1; unfold RamRange Layout.ramHi at this; omega

theorem Entry.lenBound (E : Entry eb A L items m) : (listLen m).toNat * eb < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ E.nc) E.capBound

end

end ZesuExec.Fn.F5
