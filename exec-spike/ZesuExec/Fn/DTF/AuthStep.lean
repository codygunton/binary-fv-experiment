import ZesuExec.Fn.DTF.AuthFront

/-!
# DTF: the byte loops inside the `txAuthList` loop (programme plan S7 step 4)

The five field loops of a tuple (chainId `DTF+0x2068`, nonce `DTF+0x2184`, yParity `DTF+0x2204`,
r `DTF+0x2290`, s `DTF+0x235c`) have the budget `.beL 10 11 (.slot 0x68)`: the cursor and end
registers and the list bytes left. Here:

* `curOblL`/`curObl_holdsL`: a read at the cursor of such a loop is inside the payload (`CurOk`),
  so a leaf of the loop has its obligations (`leaf_at_xo`/`leaf_call_xo`);
* `tup_keep`/`addr_keep`/`end_keep`/`authExtra_keep`: the tuple state survives a leaf that keeps
  the frame words and (but at the s loop) the field cursor `s6`/`s7` it names;
* `leaf_beL`: one loop step (cursor `+ 1`, end and list bytes kept, at most 22 instructions)
  re-establishes the loop head's assertion.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-! ## The cursor of a byte loop inside the list loop -/

def beLOf : Inner → Option (Nat × Nat × Loc)
  | .beL cur fin l => some (cur, fin, l)
  | _ => none

theorem beLOf_spec {i : Inner} {cur fin : Nat} {lo : Loc} (h : beLOf i = some (cur, fin, lo)) :
    i = .beL cur fin lo := by
  cases i with
  | beL a b c =>
    simp only [beLOf, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2]
  | _ => simp [beLOf] at h

/-- The cursor of a `.beL` loop head, as the payload offset `c` its index `x` evaluates to. -/
theorem cur_idxL {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry) (hs : d.site = none)
    (hA : (mkCut d).A σ m) (hm : Match (envOf d.shape σ m) d.shape.S m) {cur fin : Nat}
    {lo : Loc} (hbe : beLOf (budgetAt d.pc).2 = some (cur, fin, lo)) (hc32 : cur < 32) {x : Sym}
    (hx : inpIdx d.shape.S cur = some x) :
    ∃ c e, x.eval (envOf d.shape σ m) = w c ∧ m.reg (Fin.ofNat 32 cur) = σ.inp + w c ∧
      m.reg (Fin.ofNat 32 fin) = σ.inp + w e ∧ c < e ∧ e ≤ σ.len ∧ e ≤ c + 32 := by
  have hcur := cur_of_A hpc hs hA
  rw [beLOf_spec hbe] at hcur
  obtain ⟨c, e, h1, h2, hlt, hle, h32⟩ := hcur
  refine ⟨c, e, ?_, h1, h2, hlt, hle, h32⟩
  have h := reg_eval hm hc32
  rw [inpIdx_spec hx, h1] at h
  simp only [Sym.eval, BinOp.eval, env_base3] at h
  simp at h
  bv_omega

/-- An obligation of a `.beL` loop head's leaf: the read at the cursor. -/
def curOblL (d : CutData) (o : Oblig) : Bool :=
  d.site.isNone && match beLOf (budgetAt d.pc).2 with
    | some (cur, _, _) => decide (cur < 32) && match inpIdx d.shape.S cur with
      | some x => o == .inBounds 3 0 x 1 1
      | none => false
    | none => false

theorem curObl_holdsL {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hA : (mkCut d).A σ m) (hm : Match (envOf d.shape σ m) d.shape.S m) {o : Oblig}
    (h : curOblL d o = true) : o.holds (envOf d.shape σ m) := by
  unfold curOblL at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hs, h⟩ := h
  split at h
  case h_2 => cases h
  next cur fin lo hbe =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc32, h⟩ := h
  split at h
  case h_2 => cases h
  next x hx =>
  simp only [beq_iff_eq] at h
  subst h
  obtain ⟨c, e, hxc, -, -, hlt, hle, -⟩ := cur_idxL hpc hs hA hm hbe hc32 hx
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  simp only [Oblig.holds, env_size3, hxc, w, BitVec.toNat_ofNat]
  omega

/-- `CoreChk0` and every obligation a read at the `.beL` loop's cursor. -/
def CoreChkL (d : CutData) (l : Leaf) : Bool := CoreChk0 d l && l.obligs.all (curOblL d)

theorem coreChkL_obl {d : CutData} {l : Leaf} (hpc : d.pc ≠ entry)
    (hcut : CutOK (vcPlan img) (mkCut d)) (hck : CoreChkL d l = true) :
    ∀ (σ : Sig) m, (mkCut d).A σ m → (∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) →
      ∀ o ∈ l.obligs, o.holds (envOf d.shape σ m) := by
  intro σ m hA _ o ho
  unfold CoreChkL at hck
  simp only [Bool.and_eq_true, List.all_eq_true] at hck
  obtain ⟨-, hm, -, -⟩ := hcut σ m hA
  exact curObl_holdsL hpc hA hm (hck.2 o ho)

theorem coreChkL_0 {d : CutData} {l : Leaf} (hck : CoreChkL d l = true) : CoreChk0 d l = true := by
  unfold CoreChkL at hck; simp only [Bool.and_eq_true] at hck; exact hck.1

/-! ## Keeping the tuple state -/

/-- The frame words the tuple state names: list cursor `0x70`/`0x68`, payload length `0x30`,
buffer `0x58`/`0x60`, count `0x50`, tuple length `0x48`, the field's consumed length `0x2f8`, the
address `0x78`. -/
def authSlots : List Nat := [0x70, 0x68, 0x30, 0x58, 0x60, 0x50, 0x48, 0x2f8, 0x78]

/-- The leaf keeps `authSlots` and, when `regs`, the field cursor `s6`/`s7`. -/
def authKeep (d : CutData) (l : Leaf) (regs : Bool) : Bool :=
  authSlots.all (fun o => (Loc.slot o).sym l.S == (Loc.slot o).sym d.shape.S) &&
    (!regs || (l.S.reg 22 == d.shape.S.reg 22 && l.S.reg 23 == d.shape.S.reg 23))

theorem authKeep_slot {d : CutData} {l : Leaf} {regs : Bool} (h : authKeep d l regs = true)
    {o : Nat} (ho : o ∈ authSlots) : (Loc.slot o).sym l.S = (Loc.slot o).sym d.shape.S := by
  unfold authKeep at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1 o ho

theorem authKeep_regs {d : CutData} {l : Leaf} (h : authKeep d l true = true) :
    l.S.reg 22 = d.shape.S.reg 22 ∧ l.S.reg 23 = d.shape.S.reg 23 := by
  unfold authKeep at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at h
  exact h.2

theorem auth_load {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {regs : Bool} (h : authKeep d l regs = true) {o : Nat} (ho : o ∈ authSlots) :
    m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8 := by
  have hle : o + 8 ≤ frameBytes := by
    have : o ≤ 0x2f8 := by
      simp only [authSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    unfold frameBytes; omega
  exact ctx_load C hle (authKeep_slot h ho)

theorem out_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {regs : Bool} (h : authKeep d l regs = true) {n j c hh p : Nat}
    (ho : AuthOut σ m n j c hh p) : AuthOut σ m' n j c hh p :=
  authOut_mono (auth_load C h (by decide)) (auth_load C h (by decide))
    (auth_load C h (by decide)) ho

theorem buf_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {regs : Bool} (h : authKeep d l regs = true) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m')
    {n r : Nat} (hb : AuthBuf σ m Xl n r) : AuthBuf σ m' Xl n r :=
  authBuf_mono (auth_load C h (by decide)) (auth_load C h (by decide)) hX hb

/-- The loop's blocks keep their bytes across a leaf. -/
theorem ctx_blk {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ m L (Xo ++ Xl)) : BlkKept Xl m m' :=
  blkKept_of hlive (fun _ hb => List.mem_append_right _ hb)
    fun b hb => (heap_leaf C hlive).2 b (List.mem_append_right _ hb)

/-- `AuthTup` survives a leaf that keeps the tuple state and the field cursor, its values as `hV`
says. -/
theorem tup_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h : authKeep d l true = true) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {b f : Nat}
    {nx : Bool}
    (hV : ∀ c hh p j ht pt, TupV σ m (tupPay σ c hh p j ht pt) (c + hh + j + ht) f nx →
      TupV σ m' (tupPay σ c hh p j ht pt) (c + hh + j + ht) f nx)
    (ht : AuthTup σ m Xl b f nx) : AuthTup σ m' Xl b f nx := by
  obtain ⟨c, hh, p, n, j, ht', pt, q, ho, l50, hb, hd, hle, l48, hbq, hfq, hqp, r22, r23, hsf, hok,
    hnx, hv⟩ := ht
  obtain ⟨e22, e23⟩ := authKeep_regs h
  refine ⟨c, hh, p, n, j, ht', pt, q, out_keep C h ho, ?_, buf_keep C h hX hb, hd, hle, ?_, hbq,
    hfq, hqp, ?_, ?_, hsf, hok, fun hx => ?_, hV _ _ _ _ _ _ hv⟩
  · rw [auth_load C h (by decide)]; exact l50
  · rw [auth_load C h (by decide)]; exact l48
  · rw [show (22 : Fin 32) = Fin.ofNat 32 22 from rfl, ctx_reg C (by decide) (by decide) e22]
    exact r22
  · rw [show (23 : Fin 32) = Fin.ofNat 32 23 from rfl, ctx_reg C (by decide) (by decide) e23]
    exact r23
  · obtain ⟨hok', k, lk, hk⟩ := hnx hx
    exact ⟨hok', k, by rw [auth_load C h (by decide)]; exact lk, hk⟩

theorem addr_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {regs : Bool} (h : authKeep d l regs = true) (ha : AddrOk σ m) : AddrOk σ m' := by
  obtain ⟨a, la, hle⟩ := ha
  exact ⟨a, by rw [auth_load C h (by decide)]; exact la, hle⟩

/-- The leaf keeps the frame words `os`. -/
def slotsSame (d : CutData) (l : Leaf) (os : List Nat) : Bool :=
  os.all fun o => decide (o + 8 ≤ frameBytes) && (Loc.slot o).sym l.S == (Loc.slot o).sym d.shape.S

theorem ctx_slotsSame {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {os : List Nat} (h : slotsSame d l os = true) :
    ∀ o ∈ os, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8 := by
  intro o ho
  have h' := List.all_eq_true.mp h o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ctx_load C h'.1 h'.2

/-! ## The accumulator of a byte loop -/

/-- `ls'`'s symbolic values at the leaf are the source's limbs at `ls` shifted up by a byte over
`y` (limb 0) or the top byte of the limb below (`accNext`'s rule). -/
def shiftOk (S S' : SState) (y : Sym) : List Loc → List Loc → Bool
  | a :: as, a' :: as' => a.fine && a'.fine && orShift (a'.sym S') (a.sym S) y &&
      shiftOk S S' (.bin .srl (a.sym S) (.lit 56)) as as'
  | [], [] => true
  | _, _ => false

theorem shift_aux {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {A b : Nat} (hb : b < 256) :
    ∀ (ls ls' : List Loc) (k : Nat) (y : Sym), shiftOk d.shape.S l.S y ls ls' = true →
      y.eval (envOf d.shape σ m) = (if k = 0 then w b else limb A (k - 1) >>> 56) →
      (∀ i (hi : i < ls.length), ls[i].word σ m = limb A (k + i)) →
      ∀ i (hi : i < ls'.length), ls'[i].word σ m' = limb (256 * A + b) (k + i)
  | a :: as, a' :: as', k, y, h, hy, hA, i, hi => by
    simp only [shiftOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, hf'⟩, ho⟩, hr⟩ := h
    have ha := hA 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at ha
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      rw [loc_word_eval C.wf' C.hm' C.hS' hf', orShift_eval ho, ← loc_word_eval C.wf C.hm C.hS hf,
        hy, ha]
      cases k with
      | zero => simp only [if_true]; exact (limb_step0 A b hb).symm
      | succ k =>
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        exact (limb_stepS A b k hb).symm
    | succ i =>
      simp only [List.getElem_cons_succ]
      have e := shift_aux C (A := A) hb as as' (k + 1) _ hr ?_ ?_ i (by simp at hi; omega)
      · rw [e]; congr 1; omega
      · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Sym.eval_bin]
        rw [← loc_word_eval C.wf C.hm C.hS hf, ha]
        simp [BinOp.eval, Sym.eval_lit]
      · intro j hj
        have e := hA (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at e
        rw [e]; congr 1; omega
  | [], [], _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, _, _, h, _, _, _, _ => by simp [shiftOk] at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp [shiftOk] at h

/-- The limbs of `256 A + b` at `ls'` from those of `A` at `ls` and the byte `b`. -/
theorem shift_sound {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {ls ls' : List Loc} {y : Sym} (h : shiftOk d.shape.S l.S y ls ls' = true) {A b : Nat}
    (hb : b < 256) (hy : y.eval (envOf d.shape σ m) = w b) (hA : LimbsAt σ m ls A) :
    LimbsAt σ m' ls' (256 * A + b) := by
  intro i hi
  have e := shift_aux C hb ls ls' 0 y h (by simp [hy])
    (fun j hj => by rw [Nat.zero_add]; exact hA j hj) i hi
  rwa [Nat.zero_add] at e

/-- A byte loop's head (`AccAt`) after one more byte: the cursor's payload offset, the end, and the
value of one more byte at `ls'`. -/
theorem acc_next {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {c hh p j ht pt f : Nat} (hacc : AccAt σ m (tupPay σ c hh p j ht pt) (c + hh + j + ht) f)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x) {ls' : List Loc}
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs f) ls' = true) :
    ∃ jj < (tupFld (tupPay σ c hh p j ht pt) f).2.length,
      x.eval (envOf d.shape σ m) =
        w (c + hh + j + ht + (tupFld (tupPay σ c hh p j ht pt) f).1 + jj) ∧
      m.reg 11 = σ.inp + w (c + hh + j + ht + (tupFld (tupPay σ c hh p j ht pt) f).1 +
        (tupFld (tupPay σ c hh p j ht pt) f).2.length) ∧
      c + hh + j + ht + (tupFld (tupPay σ c hh p j ht pt) f).1 +
        (tupFld (tupPay σ c hh p j ht pt) f).2.length ≤ σ.len ∧
      LimbsAt σ m' ls' (be ((tupFld (tupPay σ c hh p j ht pt) f).2.take (jj + 1))) := by
  obtain ⟨jj, hjj, r10, r11, hl⟩ := hacc
  have hav : Avail σ m := C.F.common.avail
  have hplen := payload_len hav.pre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  generalize hF : tupFld (tupPay σ c hh p j ht pt) f = F at hjj r10 r11 hl ⊢
  have hget : ∀ k < F.2.length, ∃ hk : c + hh + j + ht + F.1 + k < σ.payload.length,
      F.2[k]? = some σ.payload[c + hh + j + ht + F.1 + k] := fun k hk => by
    obtain ⟨hk1, hg1⟩ := tupFld_get (tp := tupPay σ c hh p j ht pt) (i := f) (jj := k)
      (by rw [hF]; exact hk)
    rw [hF] at hk1 hg1
    obtain ⟨hk2, hg2⟩ := tupPay_get hk1
    refine ⟨by omega, ?_⟩
    rw [hg1, List.getElem?_eq_getElem hk1, hg2]
    congr 2; omega
  obtain ⟨hlast, -⟩ := hget (F.2.length - 1) (by omega)
  have hxe : x.eval (envOf d.shape σ m) = w (c + hh + j + ht + F.1 + jj) := by
    have e := reg_eval C.hm (i := 10) (by decide)
    rw [inpIdx_spec hx, show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, r10] at e
    simp only [Sym.eval, BinOp.eval, env_base3] at e
    simp at e
    simp only [w] at e ⊢
    bv_omega
  obtain ⟨hk, hg⟩ := hget jj hjj
  have hbyte : (Sym.initx 3 0 x 1 1).eval (envOf d.shape σ m) = w (F.2[jj]).toNat := by
    rw [initx_byte hav hxe hk]
    rw [List.getElem?_eq_getElem hjj, Option.some.injEq] at hg
    rw [hg]
  refine ⟨jj, hjj, hxe, r11, by omega, ?_⟩
  rw [be_take_succ _ hjj]
  exact shift_sound C hsh (F.2[jj]).isLt hbyte hl

/-- One step of a byte loop at its head: the accumulator one byte further. -/
theorem acc_step {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    {c hh p j ht pt f : Nat} (hacc : AccAt σ m (tupPay σ c hh p j ht pt) (c + hh + j + ht) f)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x) (h10 : l.S.reg 10 = .bin .add (.ptr 3 1) x)
    (h11 : l.S.reg 11 = d.shape.S.reg 11) (hne : SBool.ne (l.S.reg 10) (l.S.reg 11) ∈ l.conds)
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs f) (accLocs f) = true) :
    AccAt σ m' (tupPay σ c hh p j ht pt) (c + hh + j + ht) f := by
  obtain ⟨jj, hjj, hxe, r11, hle, hl⟩ := acc_next C hacc hx hsh
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  unfold AccAt
  generalize tupFld (tupPay σ c hh p j ht pt) f = F at hjj hxe r11 hle hl ⊢
  have hm1 : m'.reg (Fin.ofNat 32 10) = σ.inp + w (c + hh + j + ht + F.1 + (jj + 1)) := by
    rw [reg_eval C.hm' (by decide), h10]
    simp only [Sym.eval, BinOp.eval, env_base3, hxe, w]
    rw [show BitVec.ofInt 64 1 = 1 from rfl, BitVec.ofNat_add]; bv_omega
  have hm2 : m'.reg (Fin.ofNat 32 11) = m.reg 11 := by
    rw [reg_eval C.hm' (by decide), h11, ← reg_eval C.hm (by decide)]; rfl
  have hd := hc _ hne
  simp only [SBool.eval, bne_iff_ne, ne_eq] at hd
  rw [← reg_eval C.hm' (by decide), ← reg_eval C.hm' (by decide), hm1, hm2, r11] at hd
  have hj1 : jj + 1 < F.2.length := by
    rcases Nat.lt_or_ge (jj + 1) F.2.length with h' | h'
    · exact h'
    · exact absurd (by rw [show jj + 1 = F.2.length by omega]) hd
  exact ⟨jj + 1, hj1, hm1, hm2.trans r11, hl⟩

/-- The exit of a byte loop at its head (cursor plus one at the end): the field's whole value at
`ls'`. -/
theorem acc_exit {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    {c hh p j ht pt f : Nat} (hacc : AccAt σ m (tupPay σ c hh p j ht pt) (c + hh + j + ht) f)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x)
    (heq : SBool.eq (.bin .add (.ptr 3 1) x) (d.shape.S.reg 11) ∈ l.conds) {ls' : List Loc}
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs f) ls' = true) :
    LimbsAt σ m' ls' (be (tupFld (tupPay σ c hh p j ht pt) f).2) := by
  obtain ⟨jj, hjj, hxe, r11, hle, hl⟩ := acc_next C hacc hx hsh
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  generalize tupFld (tupPay σ c hh p j ht pt) f = F at hjj hxe r11 hle hl ⊢
  have hd := hc _ heq
  simp only [SBool.eval, beq_iff_eq] at hd
  rw [← reg_eval C.hm (by decide), show (Fin.ofNat 32 11 : Fin 32) = 11 from rfl, r11] at hd
  simp only [Sym.eval, BinOp.eval, env_base3, hxe, w] at hd
  rw [show BitVec.ofInt 64 1 = 1 from rfl, BitVec.ofNat_add] at hd
  have hj1 : jj + 1 = F.2.length := by
    have := inp_inj (σ := σ) (a := c + hh + j + ht + F.1 + (jj + 1))
      (b := c + hh + j + ht + F.1 + F.2.length) (by simp only [w]; bv_omega) (by omega) (by omega)
    omega
  rw [hj1, List.take_length] at hl
  exact hl

theorem tupV_acc {σ : Sig} {m : Machine} {tp : List Byte} {base f : Nat}
    (hv : TupV σ m tp base f false) (ha : AccAt σ m tp base f) : TupV σ m tp base f true :=
  let ⟨h1, h2, h3, h4, h5, _⟩ := hv
  ⟨h1, h2, h3, h4, h5, fun _ => ha⟩

/-- One step of the byte loop of field `f` (`AuthTup b f true`). -/
theorem tup_step {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) (hk : authKeep d l true = true)
    {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {f : Nat}
    (hvk : ∀ o ∈ vSlots f, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x) (h10 : l.S.reg 10 = .bin .add (.ptr 3 1) x)
    (h11 : l.S.reg 11 = d.shape.S.reg 11) (hne : SBool.ne (l.S.reg 10) (l.S.reg 11) ∈ l.conds)
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs f) (accLocs f) = true) {b : Nat}
    (ht : AuthTup σ m Xl b f true) : AuthTup σ m' Xl b f true :=
  tup_keep C hk hX (fun _ _ _ _ _ _ hv => tupV_acc (tupV_done hvk hv)
    (acc_step C hc (hv.2.2.2.2.2 rfl) hx h10 h11 hne hsh)) ht

/-- One step of the s loop (`AuthEnd 6 false true`). -/
theorem end_step {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) (hk : authKeep d l false = true)
    {Xl : List (Word × Nat)} (hX : BlkKept Xl m m')
    (hvk : ∀ o ∈ vSlots 5, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x) (h10 : l.S.reg 10 = .bin .add (.ptr 3 1) x)
    (h11 : l.S.reg 11 = d.shape.S.reg 11) (hne : SBool.ne (l.S.reg 10) (l.S.reg 11) ∈ l.conds)
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs 5) (accLocs 5) = true)
    (he : AuthEnd σ m Xl 6 false true) : AuthEnd σ m' Xl 6 false true := by
  obtain ⟨c, hh, p, n, j, ht, pt, q, ⟨ho, l50, hb, hs, h22, l48, ha, hd, hle, h5, hq, hs5, hok,
    hv⟩, -⟩ := he
  exact ⟨c, hh, p, n, j, ht, pt, q, ⟨out_keep C hk ho, by rw [auth_load C hk (by decide)]; exact l50,
    buf_keep C hk hX hb, hs, h22, by rw [auth_load C hk (by decide)]; exact l48, addr_keep C hk ha,
    hd, hle, h5, hq, hs5, hok, tupV_acc (tupV_done hvk hv)
      (acc_step C hc (hv.2.2.2.2.2 rfl) hx h10 h11 hne hsh)⟩, fun h => absurd h (by decide)⟩

/-! ## One loop step -/

/-- The list-bytes location `lo` is the same after the leaf. -/
def locKept (S S' : SState) : Loc → Bool
  | .reg i => decide (i < 32) && S'.reg i == S.reg i
  | .slot o => decide (o + 8 ≤ frameBytes) && (Loc.slot o).sym S' == (Loc.slot o).sym S

theorem locKept_word {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {lo : Loc} (h : locKept d.shape.S l.S lo = true) : lo.word σ m' = lo.word σ m := by
  cases lo with
  | reg i =>
    simp only [locKept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ctx_reg C h.1 h.1 h.2
  | slot o =>
    simp only [locKept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ctx_slot C h.1 h.2

/-- A step of a `.beL` loop back to its head: the cursor advances by one byte, the end and the
list bytes are kept, the leaf's condition says cursor and end differed, at most 22 steps. -/
def stepOkL (d : CutData) (l : Leaf) : Bool :=
  d.site.isNone && match beLOf (budgetAt d.pc).2 with
    | some (cur, fin, lo) =>
      decide (cur < 32) && decide (fin < 32) && locKept d.shape.S l.S lo &&
      decide (l.S.steps - d.shape.S.steps ≤ 22) &&
      match inpIdx d.shape.S cur with
      | some x => l.S.reg cur == .bin .add (.ptr 3 1) x && l.S.reg fin == d.shape.S.reg fin &&
          l.conds.contains (.ne (l.S.reg cur) (l.S.reg fin))
      | none => false
    | none => false

/-- A plain cut's `Extra`, with its live list. -/
theorem extra_of_A {d : CutData} {σ : Sig} {m : Machine} (hpc : d.pc ≠ entry)
    (hs : d.site = none) (hA : (mkCut d).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ Extra d.pc σ m Xl := by
  obtain ⟨L, Xo, Xl, hlive, hx, -⟩ := heapA_of hpc hs hA
  exact ⟨L, Xo, Xl, hlive, hx⟩

/-- A plain cut's `Extra`, with its live list and its buffer rows over the same blocks. -/
theorem extra_heap {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hpc : d.pc ≠ entry) (hs : d.site = none) (hA : (mkCut d).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ Extra d.pc σ m Xl ∧ SrcHeap d σ m Xo :=
  heapS_of C hpc hs hA

/-- The cursor and the budget after one step of a `.beL` loop. -/
theorem step_budgetL {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hpc : d.pc ≠ entry) (hA : (mkCut d).A σ m)
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true)
    (hlen : restLen d σ m' ≤ restLen d σ m) (h : stepOkL d l = true) :
    CurOk σ m' (budgetAt d.pc).2 ∧
      budgetOf d σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  unfold stepOkL at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hs, h⟩ := h
  split at h
  case h_2 => cases h
  next cur fin lo hbe =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc32, hf32⟩, hlk⟩, hst⟩, h⟩ := h
  split at h
  case h_2 => cases h
  next x hx =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hl1, hl2⟩, hne⟩ := h
  obtain ⟨c, e, hxc, h1, h2, hlt, hle, h32⟩ := cur_idxL hpc hs hA C.hm hbe hc32 hx
  have hm1 : m'.reg (Fin.ofNat 32 cur) = σ.inp + w (c + 1) := by
    rw [reg_eval C.hm' hc32, hl1]
    simp only [Sym.eval, BinOp.eval, env_base3, hxc, w]
    rw [show BitVec.ofInt 64 1 = 1 from rfl, BitVec.ofNat_add]; bv_omega
  have hm2 : m'.reg (Fin.ofNat 32 fin) = σ.inp + w e := by
    rw [reg_eval C.hm' hf32, hl2, ← reg_eval C.hm hf32, h2]
  have hd := hc _ hne
  simp only [SBool.eval, bne_iff_ne, ne_eq] at hd
  rw [← reg_eval C.hm' hc32, ← reg_eval C.hm' hf32, hm1, hm2] at hd
  have hce : c + 1 ≠ e := fun h' => hd (by rw [h'])
  have htb := beLOf_spec hbe
  have hlo := locKept_word C hlk
  refine ⟨by rw [htb]; exact ⟨c + 1, e, hm1, hm2, by omega, hle, by omega⟩, ?_⟩
  unfold budgetOf
  rw [htb]
  simp only [innerOf]
  rw [hm1, hm2, h1, h2, sub_inp _ (Nat.le_of_lt hlt) (by omega), sub_inp _ (by omega) (by omega),
    hlo]
  omega

/-- One step of a byte loop inside the list loop: its head's assertion again (its `Extra` by
`hxk`). -/
theorem leaf_beL (d : CutData) (l : Leaf) (hpc : d.pc ≠ entry)
    (hcut : CutOK (vcPlan img) (mkCut d)) (hsrc : SrcOk d = true) (hck : CoreChkL d l = true)
    (hex : l.exit = .at d.pc) (ht : targetOf d.pc = some d) (hat : AtChk d l d = true)
    (hlen : lenFrom d.shape.S l.S (advUse d l) d.rest (srcRest d l) d.rest = true)
    (hst : stepOkL d l = true)
    (hxk : ∀ (σ : Sig) m m' (Xl : List (Word × Nat)),
      (∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) → Ctx d l σ m m' → BlkKept Xl m m' →
      Extra d.pc σ m Xl → Extra d.pc σ m' Xl) : LeafGoal (vcPlan img) (mkCut d) l := by
  have hs : d.site = none := by
    unfold stepOkL at hst
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hst
    exact hst.1
  refine leaf_at_xo d d l hpc hcut hsrc (coreChkL_0 hck) (coreChkL_obl hpc hcut hck) hex ht hat
    fun σ m m' hA hc C => ?_
  have hl : restLen d σ m' ≤ restLen d σ m := lenFrom_sound C hlen
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C hpc hs hA
  exact ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, hxk σ m m' Xl hc C (ctx_blk C hlive) hx, .inl hsh⟩,
    step_budgetL C hpc hA hc hl hst⟩

theorem DTF.leaf_2068_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[128]! (((DTF.plan img).leaves addr% DTF + 0x2068)[0]!) :=
  fun img => leaf_beL (table[128]!) ((leavesAt addr% DTF + 0x2068)[0]!) (by decide) (DTF.cut_2068 img) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) fun σ m m' Xl hc C hX hx => by
      rw [show (table[128]!).pc = addr% DTF + 0x2068 by decide] at hx ⊢
      simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx ⊢
      exact tup_step C hc (by decide) hX (ctx_slotsSame C (os := vSlots 0) (by decide))
        (x := .var 42) (by decide) (by decide) (by decide) (by decide) (by decide) hx

theorem DTF.leaf_2184_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[131]! (((DTF.plan img).leaves addr% DTF + 0x2184)[0]!) :=
  fun img => leaf_beL (table[131]!) ((leavesAt addr% DTF + 0x2184)[0]!) (by decide) (DTF.cut_2184 img) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) fun σ m m' Xl hc C hX hx => by
      rw [show (table[131]!).pc = addr% DTF + 0x2184 by decide] at hx ⊢
      simp only [Extra, AuthExtra, tupF, Nat.reduceEqDiff, if_false, if_true, or_true,
        true_or] at hx ⊢
      exact ⟨tup_step C hc (by decide) hX (ctx_slotsSame C (os := vSlots 2) (by decide))
        (x := .var 42) (by decide) (by decide) (by decide) (by decide) (by decide) hx.1,
        addr_keep C (regs := true) (by decide) hx.2⟩

theorem DTF.leaf_2204_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[133]! (((DTF.plan img).leaves addr% DTF + 0x2204)[0]!) :=
  fun img => leaf_beL (table[133]!) ((leavesAt addr% DTF + 0x2204)[0]!) (by decide) (DTF.cut_2204 img) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) fun σ m m' Xl hc C hX hx => by
      rw [show (table[133]!).pc = addr% DTF + 0x2204 by decide] at hx ⊢
      simp only [Extra, AuthExtra, tupF, Nat.reduceEqDiff, if_false, if_true, or_true,
        true_or] at hx ⊢
      exact ⟨tup_step C hc (by decide) hX (ctx_slotsSame C (os := vSlots 3) (by decide))
        (x := .var 42) (by decide) (by decide) (by decide) (by decide) (by decide) hx.1,
        addr_keep C (regs := true) (by decide) hx.2⟩

theorem DTF.leaf_2290_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[135]! (((DTF.plan img).leaves addr% DTF + 0x2290)[0]!) :=
  fun img => leaf_beL (table[135]!) ((leavesAt addr% DTF + 0x2290)[0]!) (by decide) (DTF.cut_2290 img) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) fun σ m m' Xl hc C hX hx => by
      rw [show (table[135]!).pc = addr% DTF + 0x2290 by decide] at hx ⊢
      simp only [Extra, AuthExtra, tupF, Nat.reduceEqDiff, if_false, if_true, or_true,
        true_or] at hx ⊢
      exact ⟨tup_step C hc (by decide) hX (ctx_slotsSame C (os := vSlots 4) (by decide))
        (x := .var 42) (by decide) (by decide) (by decide) (by decide) (by decide) hx.1,
        addr_keep C (regs := true) (by decide) hx.2⟩

theorem DTF.leaf_235c_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[137]! (((DTF.plan img).leaves addr% DTF + 0x235c)[0]!) :=
  fun img => leaf_beL (table[137]!) ((leavesAt addr% DTF + 0x235c)[0]!) (by decide) (DTF.cut_235c img) (by decide)
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) fun σ m m' Xl hc C hX hx => by
      rw [show (table[137]!).pc = addr% DTF + 0x235c by decide] at hx ⊢
      simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx ⊢
      exact end_step C hc (by decide) hX (ctx_slotsSame C (os := vSlots 5) (by decide))
        (x := .var 42) (by decide) (by decide) (by decide) (by decide) (by decide) hx

end ZesuExec.Fn.DTF
