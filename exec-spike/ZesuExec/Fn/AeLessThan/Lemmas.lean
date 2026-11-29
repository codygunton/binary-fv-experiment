import ZesuExec.Fn.AeLessThan.Vc

/-!
# `buildAccessedEntries…lt`: lemmas for the cut lemmas and leaves

As `BaLessThan/Lemmas.lean` (the definitions there fix the field offset `80`, so they are
restated here for offset `4`):
* frame facts from `Pre`; `cut0_facts`, `cutF_facts`, `cutE_facts`;
* `lex_k`, `lex_19`: the result once bytes `0 … k-1` are equal;
* `bvals`: the values of the two bytes of cut `k` in its environment;
* `B_next`, `B_epi`: a byte cut's leaf to the next byte cut and to the epilogue;
* `E_post`: the epilogue's return is `Post`.
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.MergeInPlace (lexLt lexLt_irrefl ovL FrameU64 match_ovL lex_prefix lex_step
  byte_word_eq byte_word_ult init1_eval init_entry keepsB keeps_of reg_at inW_entry mem_nowrite
  slot_of slotB)

section
variable {m mh : Machine}

/-! ## The frame -/

theorem pre_frame (h : Pre m) : (frame m).toNat = (m.reg 2).toNat - fs ∧
    Layout.ramLo ≤ (frame m).toNat ∧ (m.reg 2).toNat ≤ Layout.ramHi ∧
    Layout.ramLo + fs ≤ (m.reg 2).toNat := by
  obtain ⟨-, ⟨-, hlo, hhi, -⟩, -⟩ := h
  unfold frame
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem frame_addr (h : Pre m) {j : Nat} (hj : j < fs) :
    (frame m + w j).toNat = (frame m).toNat + j := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

theorem in_frame (h : Pre m) {j : Nat} (hj : j < fs) : InRange (frame m) fs (frame m + w j) := by
  unfold InRange; rw [frame_addr h hj]; omega

theorem frame_ok (h : Pre m) : RegionOk ((frame m, fs), frameR) := by
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  have := h.2.1.1
  refine ⟨by simp [frameR], ?_, ?_⟩
  · simp only [frameR]; rw [hf]; unfold fs at *; omega
  · simp [frameR, Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

theorem rodata_ne_frame (h : Pre m) {a b : Nat} (hb : zesuImage.rodataByte? a = some b) {j : Nat}
    (hj : j < fs) : BitVec.ofNat 64 a ≠ frame m + w j := by
  intro he
  have := zesu_rodata_range hb
  obtain ⟨hf, hlo, hhi, hsp⟩ := pre_frame h
  have h2 := congrArg BitVec.toNat he
  unfold Layout.rodataHi at this; unfold Layout.ramLo at hlo
  rw [frame_addr h hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem s0_eval (b : Word) : b - w fs + BitVec.ofInt 64 (fs : Int) = b := by
  rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel b _

/-! ## Cut facts -/

theorem field_ok (hf : FieldOk m p) : RegionOk ((p + w off, klen), fieldR) :=
  ⟨by simp [fieldR], by simp [fieldR, Nat.mod_one], by simpa [fieldR] using hf.1⟩

theorem cut0_facts (h : Pre m) : Env.WF (env0 m) S0 ∧ Match (env0 m) S0 m := by
  have hh := h
  obtain ⟨-, hst, -, hx, hy, hdxy, hdxf, hdyf⟩ := hh
  refine ⟨entry_wf (m := m) [((frame m, fs), frameR), ((m.reg 10 + w off, klen), fieldR),
      ((m.reg 11 + w off, klen), fieldR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl)
    · exact frame_ok h
    · exact field_ok hx
    · exact field_ok hy
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    unfold Disjoint at *
    refine ⟨⟨?_, ?_⟩, hdxy, fun _ h => h.elim⟩ <;> simp only at * <;> omega
  · refine match_ovL ?_ (fun r j hr hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> simp [Sym.eval, entryEnv, Env.base, frame, off] <;> bv_omega
    · simp at hr
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · simpa [entryEnv, Env.base, frame] using hst.2.2.2 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hx.2 j (by simpa [entryEnv, Env.size] using hj)
      · simpa [entryEnv, Env.base] using hy.2 j (by simpa [entryEnv, Env.size] using hj)

theorem cutF_facts (h : Pre m) (hc : Common m mh) : Env.WF (envF mh) SF ∧ Match (envF mh) SF mh := by
  obtain ⟨-, h2, h8, -, hpres, -⟩ := hc
  refine ⟨?_, ?_⟩
  · have := entry_wf (m := mh) (ov := ovL [(2, .ptr 0 0), (8, .ptr 0 fs)]) (ks := [])
      [((mh.reg 2, fs), frameR)] ?_ (by simp)
    · exact this
    · simp only [List.mem_singleton]
      rintro p rfl; rw [h2]; exact frame_ok h
  · refine match_ovL ?_ (fun k j hk hj => ?_) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl)
      · simp [Sym.eval, entryEnv, Env.base]
      · simp only [Sym.eval, entryEnv, Env.base, List.getD_cons_zero, Fin.reduceOfNat]
        rw [h8, h2]; exact s0_eval _
    · simp at hk; subst hk
      simp only [entryEnv, Env.base, Env.size, List.getD_cons_zero] at hj ⊢
      rw [h2]; exact hpres j hj

theorem envE_vars (m mh : Machine) : ∀ i < 32, (envE m mh).vars i = mh.reg (Fin.ofNat 32 i) := by
  intro i hi; simp [envE, Env.setVars, show ¬ 32 ≤ i by omega, entryEnv]

theorem cutE_facts (h : Pre m) (hc : Common m mh) : Env.WF (envE m mh) SE ∧ Match (envE m mh) SE mh := by
  obtain ⟨-, h2, -, hsv, hpres, -⟩ := hc
  have hwf := entry_wf (m := mh) (ov := ovL [(2, .ptr 0 0)]) (ks := knownE)
    [((frame m, fs), frameR)] (by simp only [List.mem_singleton]; rintro p rfl; exact frame_ok h)
    (by simp)
  refine ⟨⟨hwf.len, hwf.disjoint, hwf.size, hwf.align, hwf.range⟩, ⟨by simp [SE, entryState],
    fun i => ?_, fun r j hr hj => ?_, fun k hk t ht => ?_⟩⟩
  · rw [show SE.reg i.val = if i.val = 0 then .lit 0 else
        ((ovL [(2, Sym.ptr 0 0)]) i.val).getD (.var i.val) from entryState_reg _ _ _ i]
    by_cases h0 : i.val = 0
    · simp [h0, Sym.eval, Machine.reg]
    · by_cases e2 : i.val = 2
      · have : i = 2 := Fin.ext e2
        subst this
        simp [ovL, Sym.eval, envE, Env.setVars, entryEnv, Env.base, h2]
      · have : ovL [(2, Sym.ptr 0 0)] i.val = none := by
          have : ((2 : Nat) == i.val) = false := by simpa using Ne.symm e2
          simp [ovL, List.find?, this]
        simp only [h0, this, if_false, Option.getD_none, Sym.eval_var]
        rw [envE_vars m mh _ i.isLt]
        simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  · simp [SE, entryState] at hr; subst hr
    have hj' : j < fs := by simpa [envE, Env.setVars, entryEnv, Env.size] using hj
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres j hj')
    simp [envE, Env.setVars, entryEnv, Env.base, memByte, SE, entryState, Env.byte0, hb]
  · simp only [SE, entryState, knownE, List.mem_map] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    have := hsv s hs t ht
    simp [envE, Env.setVars, entryEnv, Env.byte0, Sym.eval, this]

/-! ## The result -/

theorem key_x (m : Machine) : keyAt m (m.reg 10) = (List.range' 0 klen).map (X m) := by
  rw [← List.range_eq_range']; rfl
theorem key_y (m : Machine) : keyAt m (m.reg 11) = (List.range' 0 klen).map (Y m) := by
  rw [← List.range_eq_range']; rfl

/-- Bytes `0 … k-1` equal and byte `k` different: byte `k` decides. -/
theorem lex_k {k : Nat} (hp : ∀ j < k, X m j = Y m j) (hk : k < klen) (hne : X m k ≠ Y m k) :
    lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)) = decide ((X m k).toNat < (Y m k).toNat) := by
  rw [key_x, key_y, lex_prefix _ _ k klen hp (by omega),
    show klen - k = (klen - 1 - k) + 1 by unfold klen at *; omega, lex_step, if_neg hne]

/-- Bytes `0 … 18` equal: byte 19 decides. -/
theorem lex_19 (hp : ∀ j < 19, X m j = Y m j) :
    lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)) = decide ((X m 19).toNat < (Y m 19).toNat) := by
  by_cases he : X m 19 = Y m 19
  · rw [key_x, key_y, lex_prefix _ _ 19 klen hp (by decide), show klen - 19 = 0 + 1 by decide,
      lex_step, if_pos he, he]
    simp [lexLt]
  · exact lex_k hp (by decide) he

/-! ## A byte cut's leaves -/

/-- The registers of the byte locations. -/
def locRegs : List Nat := [29, 7, 5, 16, 14, 1, 26, 24, 22, 20, 18, 31, 30, 28, 6, 17, 15, 13, 27, 25,
  23, 21, 19]

theorem xloc_reg {j : Nat} {r : Nat} (h : xloc j = .reg r) : r ∈ locRegs := by
  unfold xloc at h; split at h <;> simp_all [locRegs] <;> (cases h; decide)
theorem yloc_reg {j : Nat} {r : Nat} (h : yloc j = .reg r) : r ∈ locRegs := by
  unfold yloc at h; split at h <;> simp_all [locRegs] <;> (cases h; decide)

theorem xloc_slot {j o : Nat} (h : xloc j = .slot o) : o + 8 ≤ fs := by
  unfold xloc at h; split at h <;> simp_all <;> (subst h; decide)
theorem yloc_slot {j o : Nat} (h : yloc j = .slot o) : o + 8 ≤ fs := by
  unfold yloc at h; split at h <;> simp_all <;> (subst h; decide)

theorem locIs_keep {f : Word} {mh m' : Machine} {l : Loc} {v : Word} (h : LocIs f mh l v)
    (hall : ∀ a, m'.mem a = mh.mem a) (hr : ∀ r, l = .reg r → m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r)) :
    LocIs f m' l v := by
  cases l with
  | reg r => simp only [LocIs] at h ⊢; rw [hr r rfl]; exact h
  | slot o => exact FrameU64.keep h fun t _ => hall _

/-- A run from a byte cut that writes nothing: `Common`, memory and the location registers
kept. -/
theorem B_step {k : Nat} {lS : SState} {m' : Machine} (hA : BA k m mh)
    (hm : Match (envF mh) lS m') (hso : SameOutside (InWritable (envF mh) SF) mh m')
    (hmem : lS.mem = []) (hlen : lS.regions.length = 1)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs) (hkeep : keepsB lS locRegs = true) :
    Common m m' ∧ (∀ a, m'.mem a = mh.mem a) ∧
      ∀ j, k ≤ j → j < klen →
        LocIs (frame m) m' (xloc j) (zx (X m j)) ∧ LocIs (frame m) m' (yloc j) (zx (Y m j)) := by
  obtain ⟨h, -, hc, -, -, hlocs⟩ := hA
  obtain ⟨hro, h2, h8, hsv, hpres, hout⟩ := hc
  have hall := mem_nowrite hm hso hmem (by simpa [SF, entryState] using hlen) fun a hw => by
    obtain ⟨k, R, j, hR, -, hj, rfl⟩ := inW_entry hw
    rcases k with _ | k
    · simp at hj; rw [h2]; exact hpres j hj
    · simp at hR
  have hk := keeps_of hm (fun _ _ => rfl) hkeep
  have r2 : m'.reg 2 = mh.reg 2 := by
    show m'.reg (Fin.ofNat 32 2) = _
    rw [reg_at hm 2, hsp]; simp [Sym.eval, envF, entryEnv, Env.base]
  have r8 : m'.reg 8 = mh.reg 8 := by
    show m'.reg (Fin.ofNat 32 8) = _
    rw [reg_at hm 8, hs0]; simp only [Sym.eval, envF, entryEnv, Env.base, List.getD_cons_zero]
    rw [h8, h2]; exact s0_eval _
  refine ⟨⟨fun a b hb => ?_, by rw [r2, h2], by rw [r8, h8], fun s hs t ht => ?_,
    fun j hj => by rw [hall]; exact hpres j hj, fun a ha => by rw [hall]; exact hout a ha⟩, hall,
    fun j h1 h2' => ?_⟩
  · rw [hall]; exact hro a b hb
  · rw [hall]; exact hsv s hs t ht
  · obtain ⟨hx, hy⟩ := hlocs j h1 h2'
    exact ⟨locIs_keep hx hall fun r hr => hk r (xloc_reg hr),
      locIs_keep hy hall fun r hr => hk r (yloc_reg hr)⟩

/-- The leaf of byte cut `k` to byte cut `k + 1`: bytes `k` equal. -/
theorem B_next {k : Nat} {lS : SState} {m' : Machine} (hA : BA k m mh) (heq : X m k = Y m k)
    (hm : Match (envF mh) lS m') (hso : SameOutside (InWritable (envF mh) SF) mh m')
    (hmem : lS.mem = []) (hlen : lS.regions.length = 1)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs) (hkeep : keepsB lS (10 :: locRegs) = true)
    (hpc : m'.pc.toNat = pcB (k + 1)) : BA (k + 1) m m' := by
  have hkl : keepsB lS locRegs = true := by
    simp only [keepsB, List.all_cons, Bool.and_eq_true] at hkeep ⊢; exact hkeep.2
  obtain ⟨hc', -, hl⟩ := B_step hA hm hso hmem hlen hsp hs0 hkl
  obtain ⟨h, -, -, hp, h10, -⟩ := hA
  refine ⟨h, hpc, hc', fun j hj => ?_, ?_, fun j h1 h2 => hl j (by omega) h2⟩
  · rcases Nat.lt_or_ge j k with hj' | hj'
    · exact hp j hj'
    · rw [show j = k by omega]; exact heq
  · have := keeps_of hm (fun _ _ => rfl) hkeep 10 (by simp)
    rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl] at this; rw [this, h10]

/-- The leaf of byte cut `k` to the epilogue: `a0` is the comparison of byte `k`, which decides. -/
theorem B_epi {k : Nat} {lS : SState} {m' : Machine} (hA : BA k m mh)
    (hres : lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)) = decide ((X m k).toNat < (Y m k).toNat))
    (hm : Match (envF mh) lS m') (hso : SameOutside (InWritable (envF mh) SF) mh m')
    (hmem : lS.mem = []) (hlen : lS.regions.length = 1)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs) (hkeep : keepsB lS locRegs = true)
    (hpc : m'.pc.toNat = epi) (ha0 : m'.reg 10 = res (decide ((X m k).toNat < (Y m k).toNat))) :
    EA m m' := by
  obtain ⟨hc', -, -⟩ := B_step hA hm hso hmem hlen hsp hs0 hkeep
  exact ⟨hA.1, hpc, hc', by rw [ha0, hres]⟩

/-- The two bytes of cut `k`, read in its environment. -/
def Loc.sym : Loc → Sym
  | .reg r => .var r
  | .slot o => .init 0 o 8

theorem loc_val {l : Loc} {v : Word} (hc : Common m mh) (h : LocIs (frame m) mh l v) :
    l.sym.eval (envF mh) = v := by
  cases l with
  | reg r => simpa [Loc.sym, LocIs, Sym.eval, entryEnv] using h
  | slot o => exact init_entry (by show FrameU64 mh (mh.reg 2) o v; rw [hc.2.1]; exact h)

theorem bvals {k : Nat} (hA : BA k m mh) (hk : k < klen) :
    (xloc k).sym.eval (envF mh) = zx (X m k) ∧ (yloc k).sym.eval (envF mh) = zx (Y m k) :=
  ⟨loc_val hA.2.2.1 (hA.2.2.2.2.2 k (Nat.le_refl k) hk).1, loc_val hA.2.2.1 (hA.2.2.2.2.2 k (Nat.le_refl k) hk).2⟩

theorem zx_eq {a b : Byte} : zx a = zx b ↔ a = b := byte_word_eq
theorem zx_ult {a b : Byte} : (zx a).ult (zx b) = decide (a.toNat < b.toNat) := byte_word_ult

/-! ## The epilogue -/

theorem inW_E {a : Word} (h : InWritable (envE m mh) SE a) : ∃ j < fs, a = frame m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hr : r = 0 := by
    rcases Nat.lt_or_ge r 1 with hc | hc
    · omega
    · simp [SE, entryState, List.getElem?_eq_none (show [frameR].length ≤ r by simp; omega)] at hR
  subst hr
  refine ⟨j, ?_, ?_⟩
  · simpa [envE, Env.setVars, entryEnv, Env.size] using hj
  · simp [envE, Env.setVars, entryEnv, Env.base]

/-- The epilogue's leaf registers: `sp` back, the saved registers reloaded, `a0` kept. -/
def retRegsB (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 fs && lS.reg 10 == .var 10 && calleeSaved.all fun i =>
    i.val == 2 || (saved.any (·.2 == i.val) && lS.reg i.val == .var (32 + i.val))

theorem E_post {lS : SState} {m' : Machine} (hA : EA m mh)
    (hm : Match (envE m mh) lS m') (hso : SameOutside (InWritable (envE m mh) SE) mh m')
    (hpc : m'.pc = (Sym.bin .and (.var 33) (.lit 18446744073709551614)).eval (envE m mh))
    (hregs : retRegsB lS = true) : Post m m' := by
  obtain ⟨h, -, hc, h10⟩ := hA
  obtain ⟨-, h2, -, -, -, hout⟩ := hc
  have hv : ∀ i, 32 ≤ i → (envE m mh).vars i = m.reg (Fin.ofNat 32 (i - 32)) := by
    intro i hi; simp [envE, Env.setVars, hi]
  simp only [retRegsB, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨⟨hsp, ha0⟩, hcs⟩ := hregs
  refine ⟨⟨?_, fun i hi => ?_⟩, fun a ha => ?_, ?_⟩
  · rw [hpc]; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    rw [hv 33 (by omega)]; rfl
  · have := List.all_eq_true.mp hcs i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
    rw [← hm.regs i]
    have e : Fin.ofNat 32 i.val = i := Fin.ext (by simp [Fin.ofNat])
    rcases this with h2' | ⟨-, he⟩
    · have : i = 2 := Fin.ext h2'
      subst this
      show Sym.eval _ (lS.reg 2) = _
      rw [hsp]
      simp only [Sym.eval_ptr, envE, Env.setVars, entryEnv, Env.base, List.getD_cons_zero]
      unfold frame; rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel _ _
    · rw [he, Sym.eval_var, hv _ (by omega), show 32 + i.val - 32 = i.val by omega, e]
  · rw [hso a fun hw => by
      obtain ⟨j, hj, rfl⟩ := inW_E hw
      exact ha (in_frame h hj)]
    exact hout a ha
  · rw [← hm.regs 10]; show Sym.eval _ (lS.reg 10) = _
    rw [ha0, Sym.eval_var, envE_vars m mh 10 (by decide)]; exact h10

/-! ## The entry -/

theorem byte0_x (m : Machine) (j : Nat) : (env0 m).byte0 1 j = X m j := by
  simp only [env0, entryEnv, Env.byte0, X, off, List.getD_cons_succ, List.getD_cons_zero]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
theorem byte0_y (m : Machine) (j : Nat) : (env0 m).byte0 2 j = Y m j := by
  simp only [env0, entryEnv, Env.byte0, Y, off, List.getD_cons_succ, List.getD_cons_zero]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

@[simp] theorem init_x (m : Machine) (j : Nat) : (Sym.init 1 j 1).eval (env0 m) = zx (X m j) := by
  rw [init1_eval, byte0_x]; rfl
@[simp] theorem init_y (m : Machine) (j : Nat) : (Sym.init 2 j 1).eval (env0 m) = zx (Y m j) := by
  rw [init1_eval, byte0_y]; rfl

theorem inW_0 {a : Word} (h : InWritable (env0 m) S0 a) : ∃ j < fs, a = frame m + w j := by
  obtain ⟨k, R, j, hR, hw, hj, rfl⟩ := inW_entry h
  rcases k with _ | _ | _ | k
  · exact ⟨j, by simpa using hj, by simp⟩
  · simp [S0] at hR; subst hR; simp [fieldR] at hw
  · simp [S0] at hR; subst hR; simp [fieldR] at hw
  · simp [S0] at hR

theorem saved_le : ∀ s ∈ saved, s.1 + 8 ≤ fs := by decide

/-- The prologue's saved registers in their slots: `Common` after the entry's run. -/
theorem E_common {lS : SState} {m' : Machine} (h : Pre m) (hm : Match (env0 m) lS m')
    (hso : SameOutside (InWritable (env0 m) S0) m m') (hlen : lS.regions.length = 3)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs)
    (hsv : saved.all (fun s => slotB lS.mem 0 s.1 (.var s.2)) = true) : Common m m' := by
  have hb : (env0 m).base 0 = frame m := by simp [env0, entryEnv, Env.base]
  refine ⟨fun a b hb' => ?_, ?_, ?_, fun s hs => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [hso _ (fun hw => by obtain ⟨j, hj, he⟩ := inW_0 hw; exact rodata_ne_frame h hb' hj he)]
    exact h.1 a b hb'
  · show m'.reg (Fin.ofNat 32 2) = _
    rw [reg_at hm 2, hsp]; simp [Sym.eval, env0, entryEnv, Env.base]
  · show m'.reg (Fin.ofNat 32 8) = _
    rw [reg_at hm 8, hs0]; simp only [Sym.eval, env0, entryEnv, Env.base, List.getD_cons_zero]
    exact s0_eval _
  · have := slot_of hm (r := 0) (by omega) (by simpa [env0, entryEnv, Env.size] using saved_le s hs)
      (List.all_eq_true.mp hsv s hs)
    rw [hb] at this; simpa [Sym.eval, env0, entryEnv] using this
  · have := hm.mem 0 j (by omega) (by simpa [env0, entryEnv, Env.size] using hj)
    rw [hb] at this; rw [this]; rfl
  · exact hso a fun hw => by obtain ⟨j, hj, rfl⟩ := inW_0 hw; exact ha (in_frame h hj)

/-- `v` at location `l` after the entry's run. -/
def locB (lS : SState) : Loc → Sym → Bool
  | .reg r, v => decide (r < 32) && lS.reg r == v
  | .slot o, v => decide (o + 8 ≤ fs) && slotB lS.mem 0 o v

def locsB (lS : SState) : Bool :=
  (List.range' 2 18).all fun j => locB lS (xloc j) (.init 1 j 1) && locB lS (yloc j) (.init 2 j 1)

theorem E_loc {lS : SState} {m' : Machine} {l : Loc} {v : Sym} (hm : Match (env0 m) lS m')
    (hlen : lS.regions.length = 3) (hl : locB lS l v = true) : LocIs (frame m) m' l (v.eval (env0 m)) := by
  cases l with
  | reg r =>
    simp only [locB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    simp only [LocIs]; rw [reg_at hm r hl.1, hl.2]
  | slot o =>
    simp only [locB, Bool.and_eq_true, decide_eq_true_eq] at hl
    have := slot_of hm (r := 0) (by omega) (by simpa [env0, entryEnv, Env.size] using hl.1) hl.2
    simpa [env0, entryEnv, Env.base] using this

/-- The entry's leaf to byte cut 2. -/
theorem E_BA2 {lS : SState} {m' : Machine} (h : Pre m) (hm : Match (env0 m) lS m')
    (hso : SameOutside (InWritable (env0 m) S0) m m') (hlen : lS.regions.length = 3)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs)
    (hsv : saved.all (fun s => slotB lS.mem 0 s.1 (.var s.2)) = true) (hlocs : locsB lS = true)
    (h10 : lS.reg 10 = .lit 1) (hp0 : X m 0 = Y m 0) (hp1 : X m 1 = Y m 1)
    (hpc : m'.pc.toNat = pcB 2) : BA 2 m m' := by
  refine ⟨h, hpc, E_common h hm hso hlen hsp hs0 hsv, fun j hj => ?_, ?_, fun j h1 h2 => ?_⟩
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> assumption
  · show m'.reg (Fin.ofNat 32 10) = _; rw [reg_at hm 10, h10]; rfl
  · have := List.all_eq_true.mp hlocs j (List.mem_range'_1.mpr ⟨h1, by unfold klen at h2; omega⟩)
    simp only [Bool.and_eq_true] at this
    have hx := E_loc hm hlen this.1
    have hy := E_loc hm hlen this.2
    rw [init_x] at hx; rw [init_y] at hy
    exact ⟨hx, hy⟩

/-- The entry's leaf to the epilogue. -/
theorem E_EA {lS : SState} {m' : Machine} (h : Pre m) (hm : Match (env0 m) lS m')
    (hso : SameOutside (InWritable (env0 m) S0) m m') (hlen : lS.regions.length = 3)
    (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 fs)
    (hsv : saved.all (fun s => slotB lS.mem 0 s.1 (.var s.2)) = true) (hpc : m'.pc.toNat = epi)
    (ha0 : m'.reg 10 = res (lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)))) : EA m m' :=
  ⟨h, hpc, E_common h hm hso hlen hsp hs0 hsv, ha0⟩

/-- The return before the prologue (byte 0 of `a0`'s field above `a1`'s). -/
theorem E_ret {lS : SState} {m' : Machine} (h : Pre m) (hm : Match (env0 m) lS m')
    (hso : SameOutside (InWritable (env0 m) S0) m m')
    (hpc : m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval (env0 m))
    (hsp : lS.reg 2 = .ptr 0 fs) (hcs : keepsB lS ((calleeSaved.map (·.val)).erase 2) = true)
    (ha0 : m'.reg 10 = res (lexLt (keyAt m (m.reg 10)) (keyAt m (m.reg 11)))) : Post m m' := by
  have hk := keeps_of hm (fun _ _ => rfl) hcs
  refine ⟨⟨by rw [hpc]; rfl, fun i hi => ?_⟩, fun a ha => ?_, ha0⟩
  · by_cases h2 : i.val = 2
    · have : i = 2 := Fin.ext h2
      subst this
      show m'.reg (Fin.ofNat 32 2) = _
      rw [reg_at hm 2, hsp]; simp only [Sym.eval_ptr, env0, entryEnv, Env.base, List.getD_cons_zero]
      exact s0_eval _
    · have := hk i.val ((List.mem_erase_of_ne h2).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
      simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using this
  · exact hso a fun hw => by obtain ⟨j, hj, rfl⟩ := inW_0 hw; exact ha (in_frame h hj)

end

end ZesuExec.Fn.AeLessThan
