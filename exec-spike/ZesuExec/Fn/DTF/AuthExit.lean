import ZesuExec.Fn.DTF.AuthBack

/-!
# DTF: the exits after the tuple's last field (programme plan S7 step 4)

From the s loop's exit (`DTF+0x235c`, leaves 1–4) and the empty s field (`DTF+0x2314`, leaves
0–3): the store path (`n < cap`, `DTF+0x1f14`), the empty buffer (`cap = 0`, `DTF+0x24b8`), the
remap call of a full buffer (return `DTF+0x249c`) and the overflow check (vacuous: `mulhu` of the
new capacity and `0x90` is 0). Tools: the address reads (`addrObl`), budgets that keep the list
term (`listOk`, `call_list_budget`), the growth rule as the code computes it (`capSym`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-! ## Obligations: the cursor and the tuple's address -/

/-- The reads of the tuple's 20-byte address (`var 79`: `S-0x2f8` minus the payload base). -/
def addrObl (o : Oblig) : Bool :=
  o == .inBounds 3 0 (.var 79) 1 8 || o == .inBounds 3 8 (.var 79) 1 8 ||
    o == .inBounds 3 16 (.var 79) 1 4

theorem addrObl_holds {sh : Shape} {σ : Sig} {m : Machine} (ha : AddrOk σ m) {o : Oblig}
    (h : addrObl o = true) : o.holds (envOf sh σ m) := by
  obtain ⟨a, la, hle⟩ := ha
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hv : (Sym.var 79).eval (envOf sh σ m) = w a := by
    rw [var_slot (by decide), show 8 * (79 - 64) = 0x78 from rfl, wordAt_of_load la,
      BitVec.add_comm, BitVec.add_sub_cancel]
  have ht : (w a).toNat = a := by simp only [w, BitVec.toNat_ofNat]; omega
  simp only [addrObl, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> simp only [Oblig.holds, env_size3, hv, ht] <;> omega

/-- Every obligation a read at the `.beL` loop's cursor or of the tuple's address. -/
def OblLA (d : CutData) (l : Leaf) : Bool := l.obligs.all (fun o => curOblL d o || addrObl o)

theorem oblLA_holds {d : CutData} {l : Leaf} (hpc : d.pc ≠ entry)
    (hcut : CutOK (vcPlan img) (mkCut d)) (hck : OblLA d l = true)
    (hadd : ∀ (σ : Sig) m, (mkCut d).A σ m → AddrOk σ m) :
    ∀ (σ : Sig) m, (mkCut d).A σ m → (∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) →
      ∀ o ∈ l.obligs, o.holds (envOf d.shape σ m) := by
  intro σ m hA _ o ho
  unfold OblLA at hck
  have h := List.all_eq_true.mp hck o ho
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨-, hm, -, -⟩ := hcut σ m hA
    exact curObl_holdsL hpc hA hm h
  · exact addrObl_holds (hadd σ m hA) h

/-! ## Budgets inside the list loop -/

def listLoc : Inner → Option Loc
  | .list l => some l
  | .beL _ _ l => some l
  | _ => none

theorem listLoc_inner {i : Inner} {lo : Loc} (h : listLoc i = some lo) (σ : Sig) (m : Machine) :
    256 * (lo.word σ m).toNat ≤ innerOf σ m i := by
  cases i with
  | list l => simp only [listLoc, Option.some.injEq] at h; subst h; simp [innerOf]
  | beL c f l => simp only [listLoc, Option.some.injEq] at h; subst h; simp [innerOf]
  | _ => simp [listLoc] at h

/-- The target's budget is the source's list term (kept by the leaf) and a constant at most the
source's less the steps. -/
def listOk (d : CutData) (l : Leaf) (pc' : Nat) : Bool :=
  match listLoc (budgetAt d.pc).2, (budgetAt pc').2 with
  | some lo, .list lo' => decide (lo = lo') && locKept d.shape.S l.S lo &&
      decide ((budgetAt pc').1 + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1)
  | _, _ => false

theorem list_budget {d d' : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hlen : restLen d' σ m' ≤ restLen d σ m) (h : listOk d l d'.pc = true) :
    CurOk σ m' (budgetAt d'.pc).2 ∧
      budgetOf d' σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  unfold listOk at h
  split at h
  · next lo lo' h1 h2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hk⟩, hK⟩ := h
    refine ⟨by rw [h2]; trivial, ?_⟩
    have hw := locKept_word C hk
    have hi := listLoc_inner h1 σ m
    have ht : innerOf σ m' (.list lo) = 256 * (lo.word σ m).toNat := by simp only [innerOf, hw]
    unfold budgetOf
    rw [h2, ht]
    omega
  · cases h

/-- A call leaf's budget when the return site's is the list term at a frame word the callee and
the leaf keep. -/
theorem call_list_budget {d d' : CutData} {l : Leaf} {s : Site} {σ : Sig} {x : Idx}
    {m m' m'' : Machine} (C : Ctx d l σ m m') (hSF : s.kind.SiteFine s = true)
    (hsite : SiteA s d'.pc σ x m') (hpost : (calleeOf s.kind).Post σ x m' m'')
    (hR : retLen d l s d' = true) {o : Nat} (ho : o + 8 ≤ frameBytes)
    (hko : s.kind.Keeps s o = true) (hk : (Loc.slot o).sym l.S = (Loc.slot o).sym d.shape.S)
    (hlo : listLoc (budgetAt d.pc).2 = some (.slot o)) (h' : (budgetAt d'.pc).2 = .list (.slot o))
    (hK : s.kind.bound + (budgetAt d'.pc).1 + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1) :
    s.kind.bound + budgetOf d' σ m'' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  have hlen := ret_len C hSF hsite hpost hR
  have hkeep := (ret_common hSF hsite hpost).2.2 o ho hko
  have hw := ctx_slot C ho hk
  have hi := listLoc_inner hlo σ m
  have e : TX.wordAt m'' (σ.fr + w o) = TX.wordAt m (σ.fr + w o) := by
    rw [← hw]; simp only [TX.wordAt, hkeep]
  simp only [Loc.word] at hi
  have ht : innerOf σ m'' (.list (.slot o)) = 256 * (TX.wordAt m (σ.fr + w o)).toNat := by
    simp only [innerOf, Loc.word, e]
  unfold budgetOf
  rw [h', ht]
  omega

/-! ## Appending the tuple -/

theorem end_addr {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} {f : Nat} {cur sl : Bool}
    (he : AuthEnd σ m Xl f cur sl) : AddrOk σ m := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, -, -, -, -, -, ha, -⟩, -⟩ := he
  exact ha

/-- A leaf's `geu (lit a) v` condition: `v ≤ a`. -/
theorem geu_le {a : Nat} {v : Word} (h : (!(BitVec.ofNat 64 a).ult v) = true) (ha : a < 2 ^ 64) :
    v.toNat ≤ a := by
  simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
    BitVec.toNat_ofNat] at h
  omega

/-! ## The tuple's values where the store reads them (`CurV`) -/

theorem skip_prefix : ∀ {k : Nat} {b : List Byte} {c : Nat}, skip (k + 1) b = some c →
    ∃ c', skip k b = some c'
  | 0, _, _, _ => ⟨0, rfl⟩
  | k + 1, b, c, h => by
    simp only [skip] at h ⊢
    split at h
    · next l hh p hd =>
      obtain ⟨c1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c', h'⟩ := skip_prefix h1
      simp only [hd, h', Option.map_some]
      exact ⟨_, rfl⟩
    · cases h

/-- The address field (checked, two fields read) has 20 bytes. -/
theorem fld1_len {tp : List Byte} {c2 : Nat} (hok : TupOk tp 2) (hs2 : skip 2 tp = some c2) :
    (tupFld tp 1).2.length = 20 := by
  obtain ⟨q1, hs1⟩ := skip_prefix hs2
  obtain ⟨h, p, hd, hl⟩ := hok 1 (by decide) q1 hs1
  simp only [tupLen, if_true] at hl
  subst hl
  have e := skip_snoc hs1 hd
  rw [hs2, Option.some.injEq] at e
  have hle := skip_le hs2
  obtain ⟨hc, -, -⟩ := field_consumed hd (by decide)
  rw [tupFld_of hs1 hd]
  simp only [TX.itemPayload, List.length_take, List.length_drop]
  unfold TX.itemConsumed at e
  omega

/-- The leaf copies the tuple's 20 address bytes (payload pointer `S-0x2f8`) to `S-0x100`. -/
def addrCopy (l : Leaf) : Bool :=
  (List.range 20).all fun j =>
    byteAt (readConst l.S 0 (624 + 8 * (j / 8)) 8) (j % 8) == some (.initx 3 j (.var 79) 1 1)

/-- A leaf after the tuple's last field: the first five fields' frame words kept, the address
copied. -/
def curChk (d : CutData) (l : Leaf) : Bool :=
  slotsSame d l [216, 168, 160, 224, 184, 136, 128, 192, 208, 200] && addrCopy l

/-- The tuple's values where the store reads them, from `EndAt` and `s`'s limbs at the leaf's end. -/
theorem cur_of {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hchk : curChk d l = true) {Xl : List (Word × Nat)} {sl : Bool} {c hh p n j ht pt q : Nat}
    (he : EndAt σ m Xl 6 sl c hh p n j ht pt q)
    (hs : LimbsAt σ m' [.reg 23, .reg 25, .reg 22, .slot 176]
      (be (tupFld (tupPay σ c hh p j ht pt) 5).2)) :
    CurV σ m' (tupVal (tupPay σ c hh p j ht pt)) := by
  simp only [curChk, Bool.and_eq_true] at hchk
  obtain ⟨hk, hac⟩ := hchk
  have hk' := ctx_slotsSame C hk
  have hav : Avail σ m := C.F.common.avail
  have hplen := payload_len hav.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs5, hok, hv⟩ := he
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv
  have hw : ∀ o ∈ [216, 168, 160, 224, 184, 136, 128, 192, 208, 200],
      (Loc.slot o).word σ m' = (Loc.slot o).word σ m := fun o ho => by
    simp only [Loc.word, TX.wordAt, hk' o ho]
  obtain ⟨a, la, hpa⟩ := h2 (by decide)
  obtain ⟨c4, hs4⟩ := skip_prefix hs5
  obtain ⟨c3, hs3⟩ := skip_prefix hs4
  obtain ⟨c2, hs2⟩ := skip_prefix hs3
  have hl20 := fld1_len (tupOk_mono hok (by decide)) hs2
  have ha20 : a + 20 ≤ σ.payload.length := by
    have := congrArg List.length hpa
    rw [hl20] at this
    simp only [List.length_take, List.length_drop] at this
    omega
  have hv79 : (Sym.var 79).eval (envOf d.shape σ m) = w a := by
    rw [var_slot (by decide), show 8 * (79 - 64) = 0x78 from rfl, wordAt_of_load la,
      BitVec.add_comm, BitVec.add_sub_cancel]
  refine ⟨limbsAt_keep (fun l hl => ?_) (h1 (by decide)),
    limbsAt_keep (fun l hl => ?_) (h5 (by decide)), hs,
    limbsAt_keep (fun l hl => ?_) (h3 (by decide)), limbsAt_keep (fun l hl => ?_) (h4 (by decide)),
    hl20, fun jj hjj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact hw _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact hw _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact hw _ (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact hw _ (by decide)
  · have hb := List.all_eq_true.mp hac jj (List.mem_range.mpr hjj)
    simp only [beq_iff_eq] at hb
    have e := loc_word_eval C.wf' C.hm' C.hS' (loc := .slot (624 + 8 * (jj / 8))) (by
      simp only [Loc.fine, decide_eq_true_eq]; unfold frameBytes; omega)
    simp only [Loc.word, Loc.sym] at e
    rw [e, byteAt_sound hb (by omega), initx_byte_at hav hv79 (by omega)]
    show _ = (tupFld (tupPay σ c hh p j ht pt) 1).2.getD jj 0
    rw [← hpa, ← List.getElem_eq_getD (h := by simp only [List.length_take, List.length_drop]; omega)]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- `s` empty: its limbs zero at the leaf's end. -/
def sZero (l : Leaf) : Bool :=
  l.S.reg 23 == .lit 0 && l.S.reg 25 == .lit 0 && l.S.reg 22 == .lit 0 &&
    readConst l.S 0 176 8 == .lit 0

/-- An empty `s` (`DTF+0x2314`'s append leaves): its check and value from the leaf's conditions,
the tuple's values at the leaf's end. -/
theorem end_2820c {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx (table[136]!) l σ m m')
    (hA : (mkCut (table[136]!)).A σ m) (h4 : σ.t = 4)
    (hc : ∀ b ∈ l.conds, b.eval (envOf (table[136]!).shape σ m) = true)
    (h1 : SBool.eq (.init 0 768 2) (.lit 0) ∈ l.conds)
    (h2 : SBool.eq (isL 0x2e0) (.lit 0) ∈ l.conds)
    (h3 : SBool.geu (.lit 32) (.init 0 744 8) ∈ l.conds)
    (h0 : SBool.eq (.init 0 744 8) (.lit 0) ∈ l.conds)
    (hchk : curChk (table[136]!) l = true) (hz : sZero l = true) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[136]!) σ m Xo ∧
      ∃ c hh p n j ht pt q, EndAt σ m Xl 6 false c hh p n j ht pt q ∧
        CurV σ m' (tupVal (tupPay σ c hh p j ht pt)) := by
  have herr := hc _ h1
  have hnl := hc _ h2
  have hge := hc _ h3
  have hp0 := hc _ h0
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl hge hp0
  obtain ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, h', p0, he, hP, -, hd⟩ :=
    end_2820s hA h4 C.F.common.2.1 C.F.common.avail herr hnl (geu_le hge (by decide))
  have hp00 : p0 = 0 := by
    rw [hP] at hp0
    have := congrArg BitVec.toNat hp0
    simp only [w, BitVec.toNat_ofNat] at this
    have := decode_p_lt hd
    omega
  subst hp00
  have hs5 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have hf : (tupFld (tupPay σ c hh p j ht pt) 5).2 = [] := by
    rw [tupFld_of hs5 hd]; simp [TX.itemPayload]
  simp only [sZero, Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨z23, z25⟩, z22⟩, z176⟩ := hz
  refine ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, he, cur_of C hchk he ?_⟩
  rw [hf]
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have hz0 : limb (be []) i = 0 := by simp [limb, be, F2.bigEndian, w]
  rw [hz0]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · simp only [List.getElem_cons_zero]
    rw [loc_word_eval C.wf' C.hm' C.hS' (loc := .reg 23) (by decide)]
    simp only [Loc.sym, z23]; rfl
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [loc_word_eval C.wf' C.hm' C.hS' (loc := .reg 25) (by decide)]
    simp only [Loc.sym, z25]; rfl
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [loc_word_eval C.wf' C.hm' C.hS' (loc := .reg 22) (by decide)]
    simp only [Loc.sym, z22]; rfl
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [loc_word_eval C.wf' C.hm' C.hS' (loc := .slot 176) (by decide)]
    simp only [Loc.sym, z176]; rfl

/-- The s loop's exit (`DTF+0x235c`, leaves 1–4): `s`'s whole value, the tuple's values at the
leaf's end. -/
theorem exit_cur {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx (table[137]!) l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf (table[137]!).shape σ m) = true)
    (heq : SBool.eq (.bin .add (.ptr 3 1) (.var 42)) ((table[137]!).shape.S.reg 11) ∈ l.conds)
    (hsh : shiftOk (table[137]!).shape.S l.S (.initx 3 0 (.var 42) 1 1) (accLocs 5)
      [.reg 23, .reg 25, .reg 22, .slot 176] = true)
    (hchk : curChk (table[137]!) l = true) {Xl : List (Word × Nat)}
    (he : AuthEnd σ m Xl 6 false true) :
    ∃ c hh p n j ht pt q, EndAt σ m Xl 6 true c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)) := by
  obtain ⟨c, hh, p, n, j, ht, pt, q, he, -⟩ := he
  refine ⟨c, hh, p, n, j, ht, pt, q, he, cur_of C hchk he ?_⟩
  exact acc_exit C hc (he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl) (by decide) heq hsh

/-- The frame words `end_app` needs: kept, the source's, and the three the leaf writes. -/
def appChk (d : CutData) (l : Leaf) : Bool :=
  [0x70, 0x68, 0x30, 0x48, 0x58, 0x60].all
      (fun o => (Loc.slot o).sym l.S == (Loc.slot o).sym d.shape.S) &&
    (Loc.slot 0x50).sym d.shape.S == .init 0 0x50 8 &&
    (Loc.slot 0x60).sym d.shape.S == .init 0 0x60 8 &&
    (Loc.slot 0x78).sym l.S == .bin .add (.init 0 0x50 8) (.lit 1) &&
    (Loc.slot 0x40).sym l.S == .bin .sll (.init 0 0x50 8) (.lit 4) &&
    (Loc.slot 0x38).sym l.S == .bin .sll (.init 0 0x50 8) (.lit 7)

theorem end_app' {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {sl : Bool}
    (he : ∃ c hh p n j ht pt q, EndAt σ m Xl 6 sl c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)))
    (hk : appChk d l = true) :
    ∃ n bp cap, AuthApp σ m' n ∧ m'.load (σ.fr + w 0x58) 8 = some bp ∧
      m'.load (σ.fr + w 0x60) 8 = some cap ∧ BufIs n 0 Xl bp cap ∧ Stored σ m' bp n ∧
      n < 2 ^ 32 ∧ (Sym.init 0 0x50 8).eval (envOf d.shape σ m) = w n ∧
      (Sym.init 0 0x60 8).eval (envOf d.shape σ m) = cap := by
  unfold appChk at hk
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    and_assoc] at hk
  obtain ⟨k70, k68, k30, k48, k58, k60, i50, i60, s78, s40, s38⟩ := hk
  exact end_app C h4 hX he k70 k68 k30 k48 k58 k60 i50 i60 s78 s40 s38

/-- The store path (`n < cap`, target `DTF+0x1f14`): room for the tuple. -/
theorem store_extra {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {sl : Bool}
    (he : ∃ c hh p n j ht pt q, EndAt σ m Xl 6 sl c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)))
    (hk : appChk d l = true)
    (hlt : ((Sym.init 0 0x50 8).eval (envOf d.shape σ m)).ult
      ((Sym.init 0 0x60 8).eval (envOf d.shape σ m)) = true) :
    Extra addr% DTF + 0x1f14 σ m' Xl := by
  obtain ⟨n, bp, cap, ha, l58, l60, ⟨hn, hc, hlive⟩, hst, hn32, e50, e60⟩ := end_app' C h4 hX he hk
  rw [e50, e60] at hlt
  simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
  rw [Nat.mod_eq_of_lt (by omega)] at hlt
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨n, ha, bp, cap, l58, l60, ⟨by omega, by omega, hlive⟩, hst⟩

/-! ## Growing the buffer -/

/-- The growth rule as the code computes it from `n` (`S-0x320`): saturating
`(n + 1) >> 1 + (n + 1) + 1`. -/
def capSym : Sym :=
  .bin .or (.bin .sub (.lit 0) (.bin .sltu
      (.bin .add (.bin .add (.bin .srl (.bin .add (.init 0 0x50 8) (.lit 1)) (.lit 1))
        (.bin .add (.init 0 0x50 8) (.lit 1))) (.lit 1))
      (.bin .add (.init 0 0x50 8) (.lit 1))))
    (.bin .add (.bin .add (.bin .srl (.bin .add (.init 0 0x50 8) (.lit 1)) (.lit 1))
      (.bin .add (.init 0 0x50 8) (.lit 1))) (.lit 1))

theorem capSym_eval {env : Env} {n : Nat} (h : (Sym.init 0 0x50 8).eval env = w n)
    (hn : n < 2 ^ 32) : capSym.eval env = w (newCap n) := by
  simp only [capSym, Sym.eval_bin, Sym.eval_lit, BinOp.eval, h]
  exact newCap_eval hn

/-- The leaf writes the new capacity, its `128`/`16` multiples and the overflow word. -/
def growChk (l : Leaf) : Bool :=
  (Loc.slot 0x08).sym l.S == capSym && (Loc.slot 0x10).sym l.S == .bin .sll capSym (.lit 7) &&
    (Loc.slot 0x18).sym l.S == .bin .sll capSym (.lit 4) &&
    (Loc.slot 0x50).sym l.S == .bin .mulhu capSym (.lit 144)

theorem grow_of {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {n : Nat} {bp : Word} (ha : AuthApp σ m' n) (l58 : m'.load (σ.fr + w 0x58) 8 = some bp)
    (l60 : m'.load (σ.fr + w 0x60) 8 = some (w n)) {Xl : List (Word × Nat)}
    (hb : BufIs n 0 Xl bp (w n)) (hst : Stored σ m' bp n)
    (hn : n < 2 ^ 32) (e50 : (Sym.init 0 0x50 8).eval (envOf d.shape σ m) = w n)
    (hg : growChk l = true) : AuthGrow σ m' Xl n := by
  simp only [growChk, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨g8, g16⟩, g24⟩, g80⟩ := hg
  have hc := capSym_eval e50 hn
  have hcl := newCap_lt hn
  have l08 := ctx_word C (o := 0x08) (by decide) g8
  have l10 := ctx_word C (o := 0x10) (by decide) g16
  have l18 := ctx_word C (o := 0x18) (by decide) g24
  have l50 := ctx_word C (o := 0x50) (by decide) g80
  simp only [Sym.eval_bin, Sym.eval_lit, hc, BinOp.eval] at l08 l10 l18 l50
  rw [show BitVec.ofNat 64 7 = w 7 from rfl, w_sll (c := 128) (by decide) (by decide)
    (by omega)] at l10
  rw [show BitVec.ofNat 64 4 = w 4 from rfl, w_sll (c := 16) (by decide) (by decide)
    (by omega)] at l18
  have h0 : BitVec.ofNat 64 ((w (newCap n)).toNat * (BitVec.ofNat 64 144).toNat / 2 ^ 64) =
      w 0 := mulhu0 (by omega)
  rw [h0] at l50
  exact ⟨ha, ⟨bp, w n, l58, l60, hb, hst⟩, l60, l08, l10, l18, l50⟩

/-- The empty buffer (`cap = 0`, target `DTF+0x24b8`): grow from no tuples, `a0 = 0`. -/
theorem grow0_extra {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {sl : Bool}
    (he : ∃ c hh p n j ht pt q, EndAt σ m Xl 6 sl c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)))
    (hk : appChk d l = true) (hg : growChk l = true)
    (h10 : l.S.reg 10 = .init 0 0x60 8)
    (h0 : (Sym.init 0 0x60 8).eval (envOf d.shape σ m) = 0) : Extra addr% DTF + 0x24b8 σ m' Xl := by
  obtain ⟨n, bp, cap, ha, l58, l60, hb, hst, hn32, e50, e60⟩ := end_app' C h4 hX he hk
  rw [e60] at h0
  subst h0
  have hn0 : n = 0 := by have := hb.1; simp at this; omega
  subst hn0
  have r10 : m'.reg 10 = 0 := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, reg_eval C.hm' (by decide), h10, e60]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨⟨0, grow_of C ha l58 l60 hb hst (by decide) e50 hg⟩, r10⟩

/-- A full buffer (`n ≥ cap ≠ 0`): `cap = n`, grow. -/
theorem grow_full {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {sl : Bool}
    (he : ∃ c hh p n j ht pt q, EndAt σ m Xl 6 sl c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)))
    (hk : appChk d l = true) (hg : growChk l = true)
    (hge : (!((Sym.init 0 0x50 8).eval (envOf d.shape σ m)).ult
      ((Sym.init 0 0x60 8).eval (envOf d.shape σ m))) = true) : ∃ n, AuthGrow σ m' Xl n := by
  obtain ⟨n, bp, cap, ha, l58, l60, hb, hst, hn32, e50, e60⟩ := end_app' C h4 hX he hk
  rw [e50, e60] at hge
  simp only [BitVec.ult, w, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt] at hge
  rw [Nat.mod_eq_of_lt (by omega)] at hge
  have hcap : cap = w n := by
    apply BitVec.eq_of_toNat_eq
    have := hb.1
    simp only [w, BitVec.toNat_ofNat]
    omega
  subst hcap
  exact ⟨n, grow_of C ha l58 l60 hb hst hn32 e50 hg⟩

/-- The overflow check never fails: `mulhu (newCap n) 0x90 = 0`. -/
theorem cap_mulhu {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} {f : Nat} {cur sl : Bool}
    (he : AuthEnd σ m Xl f cur sl)
    (i50 : (Loc.slot 0x50).sym d.shape.S = .init 0 0x50 8) :
    (Sym.bin .mulhu capSym (.lit 144)).eval (envOf d.shape σ m) = 0 := by
  obtain ⟨c, hh, p, n, j, ht, pt, q, ⟨ho, l50, -⟩, -⟩ := he
  obtain ⟨-, -, hn⟩ := out_n C.F.common.2.1 h4 ho
  have e50 : (Sym.init 0 0x50 8).eval (envOf d.shape σ m) = w n := by
    rw [src_init C (by decide) i50, wordAt_of_load l50]
  have hcl := newCap_lt hn
  simp only [Sym.eval_bin, Sym.eval_lit, capSym_eval e50 hn]
  exact mulhu0 (by omega)

/-- The remap call of a full buffer (return `DTF+0x249c`, F0: always null). -/
theorem remap_call {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (CF : CallFacts (siteAt 138) (table[138]!).pc σ m') {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m' L (Xo ++ Xl)) (hsh : SrcHeap d σ m Xo) {n : Nat} (hg : AuthGrow σ m' Xl n)
    (hR : retLen d l (siteAt 138) (table[138]!) = true)
    (hk : (Loc.slot 0x68).sym l.S = (Loc.slot 0x68).sym d.shape.S)
    (hlo : listLoc (budgetAt d.pc).2 = some (.slot 0x68))
    (hK : 9 + 2714 + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1) :
    ∃ x, IdxT d σ m (siteAt 138).kind (table[138]!).pc x m' ∧
      (IdxOk (siteAt 138).kind (table[138]!).pc σ x m' → ∀ m'',
        (calleeOf (siteAt 138).kind).Post σ x m' m'' →
        (siteAt 138).kind.bound + budgetOf (table[138]!) σ m'' +
          (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m) := by
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 (2, .fr 0) (by decide) _ rfl
  have hsx : SiteX (table[138]!).pc σ m' Xl := by
    rw [show (table[138]!).pc = addr% DTF + 0x249c by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    exact ⟨n, hg⟩
  have hidxT : IdxT d σ m (siteAt 138).kind (table[138]!).pc ([], [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive, ?_, hsx, .inl hsh⟩ <;>
      rw [show (siteAt 138).kind = .remap by decide]
    · exact ⟨CF.common.2.2.1, stack16 CF.common hsp, CF.aligned⟩
    · trivial
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 138) (table[138]!).pc σ ([], [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_list_budget C (by decide) hsite hpost hR (by decide) (by decide) hk hlo rfl
    (by rw [show (siteAt 138).kind.bound = 9 by decide]; exact hK)

/-! ## The eight exits -/

theorem DTF.leaf_235c_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[137]! (((DTF.plan img).leaves addr% DTF + 0x235c)[1]!) := by
  intro img
  refine leaf_at_xo (table[137]!) (table[123]!) ((leavesAt addr% DTF + 0x235c)[1]!) (by decide)
    (DTF.cut_235c img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_235c img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2868 hA; exact end_addr he)
    (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hlt := hc _ (show SBool.ltu (.init 0 80 8) (.init 0 96 8) ∈ _ by decide)
  simp only [SBool.eval] at hlt
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2868h C hA
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[123]!).rest) (by decide)) (by decide)⟩
  rw [show (table[123]!).pc = addr% DTF + 0x1f14 by decide]
  exact store_extra C h4 (ctx_blk C hlive) (exit_cur C hc (by decide) (by decide) (by decide) he)
    (by decide) hlt

theorem DTF.leaf_235c_2 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[137]! (((DTF.plan img).leaves addr% DTF + 0x235c)[2]!) := by
  intro img
  refine leaf_at_xo (table[137]!) (table[139]!) ((leavesAt addr% DTF + 0x235c)[2]!) (by decide)
    (DTF.cut_235c img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_235c img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2868 hA; exact end_addr he)
    (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have h0 := hc _ (show SBool.eq (.init 0 96 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at h0
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2868h C hA
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[139]!).rest) (by decide)) (by decide)⟩
  rw [show (table[139]!).pc = addr% DTF + 0x24b8 by decide]
  exact grow0_extra C h4 (ctx_blk C hlive) (exit_cur C hc (by decide) (by decide) (by decide) he)
    (by decide) (by decide) (by decide) h0

theorem DTF.leaf_235c_3 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[137]! (((DTF.plan img).leaves addr% DTF + 0x235c)[3]!) := by
  intro img
  refine leaf_call_xo (table[137]!) (table[138]!) (siteAt 138) ((leavesAt addr% DTF + 0x235c)[3]!)
    F0.entry (by decide) (DTF.cut_235c img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_235c img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2868 hA; exact end_addr he)
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hge := hc _ (show SBool.geu (.init 0 80 8) (.init 0 96 8) ∈ _ by decide)
  simp only [SBool.eval] at hge
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2868h C hA
  obtain ⟨n, hg⟩ := grow_full C h4 (ctx_blk C hlive)
    (exit_cur C hc (by decide) (by decide) (by decide) he) (by decide) (by decide) hge
  exact remap_call C CF (heap_leaf C hlive).1 hsh hg (by decide) (by decide) (by decide)
    (by decide)

theorem DTF.leaf_235c_4 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[137]! (((DTF.plan img).leaves addr% DTF + 0x235c)[4]!) := by
  intro img
  refine leaf_at_xo (table[137]!) (table[139]!) ((leavesAt addr% DTF + 0x235c)[4]!) (by decide)
    (DTF.cut_235c img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_235c img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2868 hA; exact end_addr he)
    (by decide) rfl (by decide) fun σ m m' hA hc C => ?_
  have hov := hc _ (show SBool.ne (.bin .mulhu capSym (.lit 144)) (.lit 0) ∈ _ by decide)
  obtain ⟨L, Xo, Xl, -, he⟩ := end_2868 hA
  simp only [SBool.eval, cap_mulhu C (arm4 C.F.arms (by decide)) he (by decide),
    Sym.eval_lit] at hov
  exact absurd hov (by decide)

theorem DTF.leaf_2314_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[136]! (((DTF.plan img).leaves addr% DTF + 0x2314)[0]!) := by
  intro img
  refine leaf_at_xo (table[136]!) (table[123]!) ((leavesAt addr% DTF + 0x2314)[0]!) (by decide)
    (DTF.cut_2314 img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_2314 img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2820a hA; exact end_addr he)
    (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hlt := hc _ (show SBool.ltu (.init 0 80 8) (.init 0 96 8) ∈ _ by decide)
  simp only [SBool.eval] at hlt
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2820c C hA h4 hc (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[123]!).rest) (by decide)) (by decide)⟩
  rw [show (table[123]!).pc = addr% DTF + 0x1f14 by decide]
  exact store_extra C h4 (ctx_blk C hlive) he (by decide) hlt

theorem DTF.leaf_2314_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[136]! (((DTF.plan img).leaves addr% DTF + 0x2314)[1]!) := by
  intro img
  refine leaf_at_xo (table[136]!) (table[139]!) ((leavesAt addr% DTF + 0x2314)[1]!) (by decide)
    (DTF.cut_2314 img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_2314 img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2820a hA; exact end_addr he)
    (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have h0 := hc _ (show SBool.eq (.init 0 96 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at h0
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2820c C hA h4 hc (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[139]!).rest) (by decide)) (by decide)⟩
  rw [show (table[139]!).pc = addr% DTF + 0x24b8 by decide]
  exact grow0_extra C h4 (ctx_blk C hlive) he (by decide) (by decide) (by decide) h0

theorem DTF.leaf_2314_2 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[136]! (((DTF.plan img).leaves addr% DTF + 0x2314)[2]!) := by
  intro img
  refine leaf_call_xo (table[136]!) (table[138]!) (siteAt 138) ((leavesAt addr% DTF + 0x2314)[2]!)
    F0.entry (by decide) (DTF.cut_2314 img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_2314 img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2820a hA; exact end_addr he)
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hge := hc _ (show SBool.geu (.init 0 80 8) (.init 0 96 8) ∈ _ by decide)
  simp only [SBool.eval] at hge
  obtain ⟨L, Xo, Xl, hlive, hsh, he⟩ := end_2820c C hA h4 hc (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨n, hg⟩ := grow_full C h4 (ctx_blk C hlive) he (by decide) (by decide) hge
  exact remap_call C CF (heap_leaf C hlive).1 hsh hg (by decide) (by decide) (by decide)
    (by decide)

theorem DTF.leaf_2314_3 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[136]! (((DTF.plan img).leaves addr% DTF + 0x2314)[3]!) := by
  intro img
  refine leaf_at_xo (table[136]!) (table[139]!) ((leavesAt addr% DTF + 0x2314)[3]!) (by decide)
    (DTF.cut_2314 img) (by decide) (by decide)
    (oblLA_holds (by decide) (DTF.cut_2314 img) (by decide) fun _ _ hA => by
      obtain ⟨L, Xo, Xl, -, he⟩ := end_2820a hA; exact end_addr he)
    (by decide) rfl (by decide) fun σ m m' hA hc C => ?_
  have hov := hc _ (show SBool.ne (.bin .mulhu capSym (.lit 144)) (.lit 0) ∈ _ by decide)
  obtain ⟨L, Xo, Xl, -, he⟩ := end_2820a hA
  simp only [SBool.eval, cap_mulhu C (arm4 C.F.arms (by decide)) he (by decide),
    Sym.eval_lit] at hov
  exact absurd hov (by decide)

end ZesuExec.Fn.DTF
