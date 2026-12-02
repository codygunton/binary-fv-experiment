import ZesuExec.Fn.DTF.AuthStep

/-!
# DTF: the second half of the `txAuthList` loop (programme plan S7 step 4)

After a tuple's last field (`AuthEnd`, `DTF+0x235c`/`DTF+0x2314`): `n + 1` at `S-0x2f8`,
`16 n`/`128 n` at `S-0x330`/`S-0x338` (`AuthApp`), then the store into the slot `bp + 0x90 n`
(`DTF+0x1f14`, `DTF+0x1f28`) when `n < cap`; else the growth (`AuthGrow`: remap, which is F0 and
returns null; `alloc(newCap n · 0x90, log2 alignment 4)`; `memcpy`; `free(bp, n · 0x90, 4)`;
`AuthNew`, `AuthNewF`; the store with the new block). Here: the tools those leaves share.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-! ## Small facts -/

/-- A leaf whose conditions contradict its source's assertion. -/
theorem leaf_vac (d : CutData) (l : Leaf)
    (h : ∀ (σ : Sig) m, (mkCut d).A σ m → (∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) → False) :
    LeafGoal (vcPlan img) (mkCut d) l := fun σ m hA hc => (h σ m hA hc).elim

theorem wordAt_of_load {m : Machine} {a v : Word} (h : m.load a 8 = some v) :
    TX.wordAt m a = v := by
  simp [TX.wordAt, h]

/-- A frame word of the source as the source's symbolic state reads it (`.init 0 o 8`). -/
theorem src_init {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {o : Nat} (ho : o + 8 ≤ frameBytes) (h : (Loc.slot o).sym d.shape.S = .init 0 o 8) :
    (Sym.init 0 o 8).eval (envOf d.shape σ m) = TX.wordAt m (σ.fr + w o) := by
  have e := loc_word_eval C.wf C.hm C.hS (loc := .slot o) (by simp only [Loc.fine]; simpa using ho)
  simp only [Loc.word] at e
  rw [e, h]

/-- `Ctx` keeps the frame word `o` the leaf does not write. -/
theorem ctx_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {o : Nat} (ho : o + 8 ≤ frameBytes) (h : (Loc.slot o).sym l.S = (Loc.slot o).sym d.shape.S)
    {v : Word} (hv : m.load (σ.fr + w o) 8 = some v) : m'.load (σ.fr + w o) 8 = some v := by
  rw [ctx_load C ho h]; exact hv

/-- The list's payload lies in the payload: `c + h + p ≤ len`. -/
theorem authList_le {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) {c h p : Nat}
    (hl : AuthList σ c h p) : c + h + p ≤ σ.len := by
  obtain ⟨hs, hd⟩ := hl
  have hf := fit_of_arms hpre (arms := [4]) (.inr (by simp [h4])) (by decide) hs
  obtain ⟨-, hle, -⟩ := fits_bounds hf hd
  rw [List.length_drop, payload_len hpre] at hle
  have := skip_le hs
  rw [payload_len hpre] at this
  omega

/-- The count is below `2^32`: `n ≤ j ≤ p ≤ len`. -/
theorem out_n {σ : Sig} {m : Machine} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) {n j c h p : Nat}
    (ho : AuthOut σ m n j c h p) : j ≤ p ∧ c + h + p ≤ σ.len ∧ n < 2 ^ 32 := by
  obtain ⟨hl, hs, hnj, -⟩ := ho
  have hle := authList_le hpre h4 hl
  have hj := skip_le hs
  have hlen := payload_len hpre
  simp only [TX.itemPayload, List.length_take, List.length_drop] at hj
  have := len_lt32 hpre
  omega

/-! ## Word arithmetic -/

theorem w_add1 (n : Nat) : w n + 1 = w (n + 1) := by
  simp only [w]; rw [BitVec.ofNat_add]; rfl

theorem w_sll {n k c : Nat} (hk : k < 64) (hc : 2 ^ k = c) (h : n * c < 2 ^ 64) :
    w n <<< ((w k).toNat % 64) = w (c * n) := by
  subst hc
  apply BitVec.eq_of_toNat_eq
  have hk' : (w k).toNat % 64 = k := by simp only [w, BitVec.toNat_ofNat]; omega
  have hn : n ≤ n * 2 ^ k := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  rw [hk', BitVec.toNat_shiftLeft]
  simp only [w, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h), Nat.mul_comm]

/-- The growth rule without overflow: `sat((n+1) >> 1 + (n+1) + 1) = newCap n`. -/
theorem newCap_eval {n : Nat} (hn : n < 2 ^ 32) :
    let a := w n + 1
    let s := ((a >>> ((w 1).toNat % 64)) + a) + 1
    (0 - (if s.ult a then 1 else 0)) ||| s = w (newCap n) := by
  intro a s
  have ha : a = w (n + 1) := w_add1 n
  have h1 : (w 1).toNat % 64 = 1 := by decide
  have o1 : (1 : Word).toNat = 1 := rfl
  have e1 : (w (n + 1)).toNat = n + 1 := by simp only [w, BitVec.toNat_ofNat]; omega
  have en : (w (newCap n)).toNat = newCap n := by
    simp only [w, BitVec.toNat_ofNat, newCap]; omega
  have hs : s = w (newCap n) := by
    show ((a >>> ((w 1).toNat % 64)) + a) + 1 = _
    rw [ha, h1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, e1, o1, en]
    simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one, newCap]
    omega
  have hult : s.ult a = false := by
    rw [hs, ha]
    simp only [BitVec.ult, en, e1, decide_eq_false_iff_not, Nat.not_lt]
    unfold newCap; omega
  rw [hult, hs]
  simp

theorem newCap_lt {n : Nat} (hn : n < 2 ^ 32) : newCap n < 2 ^ 34 := by
  unfold newCap; omega

/-- No overflow in `newCap n · 0x90`: `mulhu` is 0. -/
theorem mulhu0 {n : Nat} (hn : n < 2 ^ 40) : BinOp.eval .mulhu (w n) (w 144) = 0 := by
  simp only [BinOp.eval, w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)]
  rfl

/-! ## The state across a call: frame words below the outcome, the live list -/

/-- Every (aligned) frame word below `0x2e0` (the outcome slot of the list loop's `decodeItem`)
kept. -/
def LowKeep (σ : Sig) (m m' : Machine) : Prop :=
  ∀ o, o % 8 = 0 → o + 8 ≤ 0x2e0 → m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8

theorem lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {o : Nat}
    (ho : o % 8 = 0 ∧ o + 8 ≤ 0x2e0) {v : Word} (hv : m.load (σ.fr + w o) 8 = some v) :
    m'.load (σ.fr + w o) 8 = some v := by
  rw [h o ho.1 ho.2]; exact hv

theorem out_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {n j c hh p : Nat}
    (ho : AuthOut σ m n j c hh p) : AuthOut σ m' n j c hh p :=
  authOut_mono (h _ (by decide) (by decide)) (h _ (by decide) (by decide))
    (h _ (by decide) (by decide)) ho

theorem buf_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {Xl : List (Word × Nat)}
    (hX : BlkKept Xl m m') {n r : Nat} (hb : AuthBuf σ m Xl n r) : AuthBuf σ m' Xl n r :=
  authBuf_mono (h _ (by decide) (by decide)) (h _ (by decide) (by decide)) hX hb

/-- The leaf keeps every aligned frame word below `0x2e0`. -/
def lowKept (d : CutData) (l : Leaf) : Bool :=
  (List.range 92).all fun k => (Loc.slot (8 * k)).sym l.S == (Loc.slot (8 * k)).sym d.shape.S

theorem ctx_lowKeep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h : lowKept d l = true) : LowKeep σ m m' := by
  intro o h8 ho
  obtain ⟨k, rfl⟩ : ∃ k, o = 8 * k := ⟨o / 8, by omega⟩
  have hk := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hk
  exact ctx_load C (by unfold frameBytes; omega) hk

/-- `s6`, `s7`, `s9` kept (where `CurV` holds `s`). -/
def SKeep (m m' : Machine) : Prop :=
  m'.reg 22 = m.reg 22 ∧ m'.reg 23 = m.reg 23 ∧ m'.reg 25 = m.reg 25

def sKept (d : CutData) (l : Leaf) : Bool :=
  l.S.reg 22 == d.shape.S.reg 22 && l.S.reg 23 == d.shape.S.reg 23 &&
    l.S.reg 25 == d.shape.S.reg 25

theorem ctx_sKeep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h : sKept d l = true) : SKeep m m' := by
  simp only [sKept, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h22, h23⟩, h25⟩ := h
  exact ⟨reg_eval C.hm' (i := 22) (by decide) |>.trans (by rw [h22, ← reg_eval C.hm (by decide)]; rfl),
    reg_eval C.hm' (i := 23) (by decide) |>.trans (by rw [h23, ← reg_eval C.hm (by decide)]; rfl),
    reg_eval C.hm' (i := 25) (by decide) |>.trans (by rw [h25, ← reg_eval C.hm (by decide)]; rfl)⟩

theorem ret_sKeep {mc m : Machine} (h : Returns mc m) : SKeep mc m :=
  ⟨h.2 22 (by decide), h.2 23 (by decide), h.2 25 (by decide)⟩

/-- The frame words `CurV` names. -/
def curSlots : List Nat := [216, 168, 160, 224, 184, 136, 128, 192, 176, 208, 200, 624, 632, 640]

theorem curV_keep {σ : Sig} {m m' : Machine} {t : Auth}
    (hk : ∀ o ∈ curSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hr : SKeep m m')
    (hv : CurV σ m t) : CurV σ m' t := by
  obtain ⟨h0, h1, h2, h3, h4, hl, ha⟩ := hv
  have hw : ∀ o ∈ curSlots, (Loc.slot o).word σ m' = (Loc.slot o).word σ m := fun o ho => by
    simp only [Loc.word, TX.wordAt, hk o ho]
  refine ⟨limbsAt_keep ?_ h0, limbsAt_keep ?_ h1, limbsAt_keep ?_ h2, limbsAt_keep ?_ h3,
    limbsAt_keep ?_ h4, hl, fun j hj => ?_⟩
  all_goals try (intro l hl'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl')
  · rcases hl' with rfl | rfl | rfl | rfl <;> exact hw _ (by decide)
  · rcases hl' with rfl | rfl | rfl | rfl <;> exact hw _ (by decide)
  · rcases hl' with rfl | rfl | rfl | rfl
    · exact hr.2.1
    · exact hr.2.2
    · exact hr.1
    · exact hw _ (by decide)
  · subst hl'; exact hw _ (by decide)
  · subst hl'; exact hw _ (by decide)
  · have e := hw (624 + 8 * (j / 8)) (by
      have : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide)
    simp only [Loc.word] at e
    rw [e]; exact ha j hj

theorem addr_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') (ha : AddrOk σ m) :
    AddrOk σ m' := by
  obtain ⟨a, la, hle⟩ := ha
  exact ⟨a, lk h (by decide) la, hle⟩

theorem end_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {Xl : List (Word × Nat)}
    (hX : BlkKept Xl m m') {f : Nat} {cur sl : Bool} (he : AuthEnd σ m Xl f cur sl) :
    AuthEnd σ m' Xl f false false :=
  end_mono (fun o ho => h o
    (by simp only [endSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
    (by simp only [endSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) hX he

theorem cur_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') (hr : SKeep m m') {n : Nat}
    (hc : AuthCur σ m n) : AuthCur σ m' n := by
  obtain ⟨c, hh, p, j, k, ho, hs, hk, l48, hok, hv⟩ := hc
  exact ⟨c, hh, p, j, k, out_lk h ho, hs, hk, lk h (by decide) l48, hok,
    curV_keep (fun o ho => h o
      (by simp only [curSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
      (by simp only [curSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) hr hv⟩

theorem app_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') (hr : SKeep m m') {n : Nat}
    (ha : AuthApp σ m n) : AuthApp σ m' n := by
  obtain ⟨hc, l78, l40, l38⟩ := ha
  exact ⟨cur_lk h hr hc, lk h (by decide) l78, lk h (by decide) l40, lk h (by decide) l38⟩

theorem grow_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') (hr : SKeep m m')
    {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {n : Nat} (hg : AuthGrow σ m Xl n) :
    AuthGrow σ m' Xl n := by
  obtain ⟨ha, hb, l60, l08, l10, l18, l50⟩ := hg
  exact ⟨app_lk h hr ha, buf_lk h hX hb, lk h (by decide) l60, lk h (by decide) l08,
    lk h (by decide) l10, lk h (by decide) l18, lk h (by decide) l50⟩

theorem new_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') (hr : SKeep m m')
    {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {n : Nat} (hn : AuthNew σ m Xl n) :
    AuthNew σ m' Xl n := by
  obtain ⟨ha, bp, newp, l58, l60, l08, l50, h1, h2, hs, hap⟩ := hn
  refine ⟨app_lk h hr ha, bp, newp, lk h (by decide) l58, lk h (by decide) l60,
    lk h (by decide) l08, lk h (by decide) l50, h1, h2, ?_, hap⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m' bp
  exact stored_xfer (fun j hj => hX _ (h2 hpos) j (by simp only; omega)) hs

theorem done_lk {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {Xl : List (Word × Nat)}
    (hX : BlkKept Xl m m') {n : Nat} (hd : AuthDone σ m Xl n) : AuthDone σ m' Xl n := by
  obtain ⟨c, hh, p, hl, hs, hn, l78, l30, hp, hb, hok⟩ := hd
  exact ⟨c, hh, p, hl, hs, hn, lk h (by decide) l78, lk h (by decide) l30, hp, buf_lk h hX hb,
    hok⟩

/-- What a return gives at the return site: the frame below the outcome slot and the live list
kept, for `decodeItem` (outcome at `0x2e0`) and `remap`. -/
theorem ret_keep {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hSF : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m)
    (hk : ∀ o, o + 8 ≤ 0x2e0 → s.kind.Keeps s o = true) : LowKeep σ mc m := by
  obtain ⟨-, -, hkeep⟩ := ret_common hSF hsite hpost
  exact fun o _ ho => hkeep o (by unfold frameBytes; omega) (hk o ho)

theorem remap_live {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : Kind.SiteFine .remap s = true) (hsite : SiteA s r σ x mc) (hq : F0.Post mc m)
    (hp : Preserved mc m) {L X : List (Word × Nat)} (hlive : Live σ mc L X) : Live σ m L X := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  simp only [Kind.SiteFine, beq_iff_eq] at hk
  have r2 := sp_fr hsite hk
  have e2 := below_fr_toNat hpre
  have hfr := fr_toNat hpre
  obtain ⟨-, -, hso⟩ := hq
  refine live_keep hlive hso hp fun a h hl => ?_
  rw [r2] at h
  have hsp := pre_sp hpre
  unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
  exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
    h).2 (priv_sub hpre hlive hl)

/-- `memcpy` keeps a live list whose blocks hold its destination. -/
theorem memcpy_liveL {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : MemcpyPost mc m)
    (hp : Preserved mc m) {L X : List (Word × Nat)} (hlive : Live σ mc L X)
    (hdst : ∀ a, InRange (mc.reg 10) (mc.reg 12).toNat a → InLive L a) : Live σ m L X := by
  have hpre := hc.2.1
  have hq' : ziskMemcpy mc = some m := hq
  refine live_keep hlive (R := fun a => InRange (mc.reg 10) (mc.reg 12).toNat a ∨
    InRange TX.scratch 8 a) (fun a ha => memcpy_out hq' (fun h => ha (.inl h))
      (fun h => ha (.inr h))) hp fun a h hP => ?_
  rcases h with h | h
  · exact σ.A.priv_not_live L a hP (hdst a h)
  · exact (scratch_R hpre h).2.1 (priv_sub hpre hlive hP)

/-- Blocks `Y` of DTF's `X` whose bytes the step's writes `R` miss keep them. -/
theorem blk_of_so {σ : Sig} {mc m : Machine} {L X Y : List (Word × Nat)} (hlive : Live σ mc L X)
    (hY : ∀ b ∈ Y, b ∈ X) {R : Word → Prop} (hso : SameOutside R mc m)
    (hR : ∀ b ∈ Y, ∀ a, InRange b.1 b.2 a → ¬ R a) : BlkKept Y mc m :=
  blkKept_of hlive hY fun b hb a ha => hso a (hR b hb a ha)

/-- `decodeItem` writes its outcome and its stack only: DTF's blocks keep their bytes. -/
theorem f2_blk {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : Kind.SiteFine .f2 s = true) (hsite : SiteA s r σ x mc) (hq : F2.Post mc m)
    {L X Y : List (Word × Nat)} (hlive : Live σ mc L X) (hY : ∀ b ∈ Y, b ∈ X) :
    BlkKept Y mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  simp only [Kind.SiteFine, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨h2, h10⟩ := hk
  cases h10' : regFr s 10 with
  | none => simp [h10'] at h10
  | some ka =>
    simp only [h10', decide_eq_true_eq] at h10
    have r10 : mc.reg 10 = σ.fr + w ka := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10')) _ rfl
    have r2 := sp_fr hsite h2
    have e10 := fr_add_toNat hpre (k := ka) (by omega)
    have e2 := below_fr_toNat hpre
    obtain ⟨-, hso, -⟩ := hq
    refine blk_of_so hlive hY hso fun b hb a ha h => ?_
    have hg := blk_gpriv hlive (hY b hb) ha
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    rcases h with h | h
    · rw [r10] at h
      exact (stack_R hpre (by rw [e10]; unfold stackBytes TX.stackBytes; omega) (by rw [e10]; omega)
        h).2 hg
    · rw [r2] at h
      exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
        h).2 hg

/-! ## After the tuple's last field -/

theorem end_2868 {σ : Sig} {m : Machine} (hA : (mkCut (table[137]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ AuthEnd σ m Xl 6 false true := by
  obtain ⟨L, Xo, Xl, hlive, hx⟩ := extra_of_A (d := table[137]!) (by decide) (by decide) hA
  rw [show (table[137]!).pc = addr% DTF + 0x235c by decide] at hx
  exact ⟨L, Xo, Xl, hlive, by simpa [Extra, AuthExtra] using hx⟩

/-- `end_2868` with the source's rows over the same blocks. -/
theorem end_2868h {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx (table[137]!) l σ m m')
    (hA : (mkCut (table[137]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[137]!) σ m Xo ∧
      AuthEnd σ m Xl 6 false true := by
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[137]!).pc = addr% DTF + 0x235c by decide] at hx
  exact ⟨L, Xo, Xl, hlive, hsh, by simpa [Extra, AuthExtra] using hx⟩

/-- At a return site `table[i]!` of a `decodeItem` call (outcome at `fr + ko`): the call
machine's `SiteX` with its live list (kept by the call) and the site's rows over its blocks, the
loop's blocks kept, the frame below the outcome, `s6`/`s7` kept, and the outcome of the call on
any payload slice its input was. -/
theorem f2_ret {i : Nat} {σ : Sig} {m : Machine} (hne : (table[i]!).pc ≠ entry)
    (hpl : (table[i]!).plain = false) (hkd : (siteAt i).kind = .f2)
    (hSF : (siteAt i).kind.SiteFine (siteAt i) = true) {ko : Nat}
    (h10 : regFr (siteAt i) 10 = some ko) (hko : ko + 40 + 104 ≤ frameBytes)
    (hA : (mkCut (table[i]!)).A σ m) :
    ∃ mc L Xo Xl, SiteX (table[i]!).pc σ mc Xl ∧ Live σ m L (Xo ++ Xl) ∧
      SrcHeap (table[i]!) σ m Xo ∧ BlkKept Xl mc m ∧
      ArmOk σ (siteAt i).arms ∧ PreAt img σ.A σ.g σ.m ∧
      (∀ o, o + 8 ≤ ko → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8) ∧
      m.reg 22 = mc.reg 22 ∧ m.reg 23 = mc.reg 23 ∧
      ∀ X n, mc.reg 11 = σ.inp + w X → mc.reg 12 = w n → X + n ≤ σ.len →
        ∃ before, BytesAt m (σ.fr + w ko)
          (F2.result40 (σ.inp + w X) ((σ.payload.drop X).take n) before) := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts hne hpl hA
  have hq : F2.Post mc m := by have := hpost.1; rw [hkd] at this; exact this
  have hSF' : Kind.SiteFine .f2 (siteAt i) = true := by rw [← hkd]; exact hSF
  obtain ⟨hret, -, hkeep⟩ := ret_common hSF hsite hpost
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at hpl (ret_site hne hpl hA) hSF (.inl (by rw [hkd]; decide)) hsite hpost
    hlive hix hb
  have hout : mc.reg 10 = σ.fr + w ko := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10)) _ rfl
  refine ⟨mc, L, Xo, Xl, hsx, f2_live hSF' hsite hq hpost.2 hlive, hsh,
    f2_blk hSF' hsite hq hlive fun _ hb => List.mem_append_right _ hb, hsite.2.2.2.1,
    hsite.2.1.2.1,
    fun o ho => hkeep o
    (by omega) (by rw [hkd]; simp only [Kind.Keeps, h10, decide_eq_true_eq]; omega),
    hret.2 22 (by decide), hret.2 23 (by decide),
    fun X n h11 h12 hXn => f2_post_cur hsite.2.1 hq hout (by omega) h11 h12 hXn⟩

/-- A field's outcome (`fr + 0x2e0`) on `n` payload bytes from `X` whose header fits: no error and
not a list give the string's header `h` and payload length `p`, the payload length and consumed
words, and (nonempty) the payload at `X + h`. -/
theorem field_dec {sh : Shape} {σ : Sig} {m : Machine} {X n : Nat} {before : List Byte}
    (hav : Avail σ m)
    (hres : BytesAt m (σ.fr + w 0x2e0)
      (F2.result40 (σ.inp + w X) ((σ.payload.drop X).take n) before))
    (hf : TX.HeaderFits ((σ.payload.drop X).take n))
    (herr : (Sym.init 0 768 2).eval (envOf sh σ m) = 0)
    (hnl : (isL 0x2e0).eval (envOf sh σ m) = 0) :
    ∃ h p, F2.decode ((σ.payload.drop X).take n) = .success false h p ∧
      (Sym.init 0 744 8).eval (envOf sh σ m) = w p ∧
      (Sym.init 0 760 8).eval (envOf sh σ m) = w (h + p) ∧ 1 ≤ h + p ∧ h + p ≤ n ∧
      h + p < 2 ^ 64 ∧ (p ≠ 0 → TX.wordAt m (σ.fr + w 0x2e0) = σ.inp + w (X + h)) ∧
      (h = 0 → p = 1) := by
  have hne := res_ok (ko := 0x2e0) (by decide) hres herr
  cases hd : F2.decode ((σ.payload.drop X).take n) with
  | error => exact absurd hd hne
  | success l h p =>
  obtain ⟨hL, hP, hK, hW⟩ := res_words (sh := sh) hav (by decide) hres hd
  have hl : l = false := by
    cases l with
    | false => rfl
    | true => rw [hL, if_pos rfl] at hnl; exact absurd hnl (by decide)
  subst hl
  obtain ⟨h0, hle, h64⟩ := fits_bounds hf hd
  simp only [List.length_take, List.length_drop] at hle
  refine ⟨h, p, rfl, hP, hK, by omega, by omega, h64, fun hp => ?_, fun h0 => ?_⟩
  · rw [hW, if_neg (fun h128 => hp (by simp [(decode_hdr hd).2 h128]))]
    simp only [w]; rw [add_add_ofNat]
  · subst h0; exact decode_h0 hd

/-- An item that decodes is not empty. -/
theorem decode_ne_nil {b : List Byte} {l : Bool} {h p : Nat} (hd : F2.decode b = .success l h p) :
    0 < b.length := by
  cases b with
  | nil => simp [F2.decode] at hd
  | cons => simp

/-- At `s`'s return site (`DTF+0x2314`): the tuple state without the field cursor with its live
list and the site's rows over its blocks, and the outcome on the slice from field 5. -/
theorem end_2820 {σ : Sig} {m : Machine} (hA : (mkCut (table[136]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[136]!) σ m Xo ∧ ∃ c hh p n j ht pt q before,
      EndAt σ m Xl 5 false c hh p n j ht pt q ∧
      BytesAt m (σ.fr + w 0x2e0) (F2.result40 (σ.inp + w (c + hh + j + ht + q))
        ((σ.payload.drop (c + hh + j + ht + q)).take (pt - q)) before) := by
  obtain ⟨mc, L, Xo, Xl, hsx, hlive, hsh, hX, harm, hpre, hk, -, -, hout⟩ :=
    f2_ret (i := 136) (ko := 0x2e0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  rw [show (table[136]!).pc = addr% DTF + 0x2314 by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true, or_false] at hsx
  obtain ⟨c, hh, p, n, j, ht, pt, q, he, hcur⟩ := hsx
  obtain ⟨a11, a12⟩ := hcur rfl
  have h4 : σ.t = 4 := arm4 harm (by decide)
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 he.1
  have hle := he.2.2.2.2.2.2.2.2.1
  have hqp := he.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨before, hres⟩ := hout _ _ a11 a12 (by omega)
  refine ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, before, endAt_mono (fun o ho => hk o (by
    simp only [endSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) hX he,
    hres⟩

/-- At `DTF+0x2314` without the field cursor. -/
theorem end_2820a {σ : Sig} {m : Machine} (hA : (mkCut (table[136]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ AuthEnd σ m Xl 5 false false := by
  obtain ⟨L, Xo, Xl, hlive, -, c, hh, p, n, j, ht, pt, q, -, he, -⟩ := end_2820 hA
  exact ⟨L, Xo, Xl, hlive, c, hh, p, n, j, ht, pt, q, he, fun h => absurd h (by decide)⟩

/-- `s`'s check from its outcome: no error, not a list, at most 32 bytes. -/
theorem end_s {sh : Shape} {σ : Sig} {m : Machine} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4)
    (hav : Avail σ m) {Xl : List (Word × Nat)} {c hh p n j ht pt q : Nat} {before : List Byte}
    (he : EndAt σ m Xl 5 false c hh p n j ht pt q)
    (hres : BytesAt m (σ.fr + w 0x2e0) (F2.result40 (σ.inp + w (c + hh + j + ht + q))
      ((σ.payload.drop (c + hh + j + ht + q)).take (pt - q)) before))
    (herr : (Sym.init 0 768 2).eval (envOf sh σ m) = 0)
    (hnl : (isL 0x2e0).eval (envOf sh σ m) = 0)
    (hp32 : ((Sym.init 0 744 8).eval (envOf sh σ m)).toNat ≤ 32) :
    EndAt σ m Xl 6 false c hh p n j ht pt q ∧ ∃ h' p0,
      (Sym.init 0 744 8).eval (envOf sh σ m) = w p0 ∧
      p0 ≤ 32 ∧ (Sym.init 0 760 8).eval (envOf sh σ m) = w (h' + p0) ∧ 1 ≤ h' + p0 ∧
      h' + p0 ≤ pt - q ∧
      (p0 ≠ 0 → TX.wordAt m (σ.fr + w 0x2e0) = σ.inp + w (c + hh + j + ht + q + h')) ∧
      F2.decode ((tupPay σ c hh p j ht pt).drop q) = .success false h' p0 := by
  obtain ⟨ho, l50, hb, hs, h22, l48, ha, hd, hle, h5, hq, hs5, hok, hv⟩ := he
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 ho
  have hlen := payload_len hpre
  have hqp : q < pt := by
    have hne := res_ok (ko := 0x2e0) (sh := sh) (by decide) hres herr
    refine Nat.lt_of_not_le fun hh' => hne ?_
    rw [show pt - q = 0 by omega]
    simp [F2.decode]
  have hf := field_fits hpre h4 ho.1 ho.2.1 (by have := ho.2.2.1; omega)
    (by rw [List.length_drop, hlen]; omega) hd hle hs5 (by omega)
  rw [tupPay_drop hle] at hf
  obtain ⟨h', p0, hd', hP, hK, h1, hkn, h64, hW, -⟩ := field_dec hav hres hf herr hnl
  have hp0 : p0 ≤ 32 := by
    rw [hP] at hp32; simp only [w, BitVec.toNat_ofNat] at hp32; omega
  refine ⟨⟨ho, l50, hb, hs, h22, l48, ha, hd, hle, h5, hq, hs5,
    tupOk_succ hok hs5 (by rw [tupPay_drop hle]; exact hd') (by simp [tupLen]; omega), hv⟩,
    h', p0, hP, hp0, hK, h1, hkn, hW, by rw [tupPay_drop hle]; exact hd'⟩

/-- At `DTF+0x2314` with `s` checked (empty `s`'s leaves): `s`'s payload length `p0`. -/
theorem end_2820s {σ : Sig} {m : Machine} (hA : (mkCut (table[136]!)).A σ m) (h4 : σ.t = 4)
    (hpre : PreAt img σ.A σ.g σ.m) (hav : Avail σ m)
    (herr : (Sym.init 0 768 2).eval (envOf (table[136]!).shape σ m) = 0)
    (hnl : (isL 0x2e0).eval (envOf (table[136]!).shape σ m) = 0)
    (hp32 : ((Sym.init 0 744 8).eval (envOf (table[136]!).shape σ m)).toNat ≤ 32) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[136]!) σ m Xo ∧
      ∃ c hh p n j ht pt q h' p0, EndAt σ m Xl 6 false c hh p n j ht pt q ∧
        (Sym.init 0 744 8).eval (envOf (table[136]!).shape σ m) = w p0 ∧ p0 ≤ 32 ∧
        F2.decode ((tupPay σ c hh p j ht pt).drop q) = .success false h' p0 := by
  obtain ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, before, he, hres⟩ := end_2820 hA
  obtain ⟨he6, h', p0, hP, hp0, -, -, -, -, hd⟩ := end_s hpre h4 hav he hres herr hnl hp32
  exact ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, h', p0, he6, hP, hp0, hd⟩

/-- A leaf after the tuple's last field writes `n + 1`, `16 n`, `128 n` and keeps the list
cursor, the payload and tuple lengths and the buffer; the tuple's values where the store reads
them (`hcv`, at the leaf's end). -/
theorem end_app {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m') {sl : Bool}
    (he : ∃ c hh p n j ht pt q, EndAt σ m Xl 6 sl c hh p n j ht pt q ∧
      CurV σ m' (tupVal (tupPay σ c hh p j ht pt)))
    (k70 : (Loc.slot 0x70).sym l.S = (Loc.slot 0x70).sym d.shape.S)
    (k68 : (Loc.slot 0x68).sym l.S = (Loc.slot 0x68).sym d.shape.S)
    (k30 : (Loc.slot 0x30).sym l.S = (Loc.slot 0x30).sym d.shape.S)
    (k48 : (Loc.slot 0x48).sym l.S = (Loc.slot 0x48).sym d.shape.S)
    (k58 : (Loc.slot 0x58).sym l.S = (Loc.slot 0x58).sym d.shape.S)
    (k60 : (Loc.slot 0x60).sym l.S = (Loc.slot 0x60).sym d.shape.S)
    (i50 : (Loc.slot 0x50).sym d.shape.S = .init 0 0x50 8)
    (i60 : (Loc.slot 0x60).sym d.shape.S = .init 0 0x60 8)
    (s78 : (Loc.slot 0x78).sym l.S = .bin .add (.init 0 0x50 8) (.lit 1))
    (s40 : (Loc.slot 0x40).sym l.S = .bin .sll (.init 0 0x50 8) (.lit 4))
    (s38 : (Loc.slot 0x38).sym l.S = .bin .sll (.init 0 0x50 8) (.lit 7)) :
    ∃ n bp cap, AuthApp σ m' n ∧ m'.load (σ.fr + w 0x58) 8 = some bp ∧
      m'.load (σ.fr + w 0x60) 8 = some cap ∧ BufIs n 0 Xl bp cap ∧ Stored σ m' bp n ∧
      n < 2 ^ 32 ∧ (Sym.init 0 0x50 8).eval (envOf d.shape σ m) = w n ∧
      (Sym.init 0 0x60 8).eval (envOf d.shape σ m) = cap := by
  obtain ⟨c, hh, p, n, j, ht, pt, q, ⟨ho, l50, ⟨bp, cap, l58, l60, hbi, hst⟩, hs, hk, l48, -, hd,
    hle, h5, -, hs5, hok, -⟩, hcv⟩ := he
  have h6 : 6 ≤ pt := by
    obtain ⟨_, _, hd5, -⟩ := hok 5 (by decide) q hs5
    have h1 := decode_ne_nil hd5
    have h2 : (tupPay σ c hh p j ht pt).length ≤ pt := by
      simp only [tupPay, TX.itemPayload]; exact List.length_take_le _ _
    rw [List.length_drop] at h1
    omega
  have hok' : AuthsOk (TX.itemPayload (σ.payload.drop c) hh p) (n + 1) :=
    authsOk_succ ho.2.2.2.2.2.2 ho.2.1 (tupleOk_of hd h6 hok)
  have hpre := C.F.common.2.1
  obtain ⟨-, -, hn⟩ := out_n hpre h4 ho
  have e50 : (Sym.init 0 0x50 8).eval (envOf d.shape σ m) = w n := by
    rw [src_init C (by decide) i50, wordAt_of_load l50]
  have e60 : (Sym.init 0 0x60 8).eval (envOf d.shape σ m) = cap := by
    rw [src_init C (by decide) i60, wordAt_of_load l60]
  have l78 := ctx_word C (o := 0x78) (by decide) s78
  have l40 := ctx_word C (o := 0x40) (by decide) s40
  have l38 := ctx_word C (o := 0x38) (by decide) s38
  simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, e50] at l78 l40 l38
  rw [show w n + 1#64 = w (n + 1) from w_add1 n] at l78
  rw [show BitVec.ofNat 64 4 = w 4 from rfl, w_sll (c := 16) (by decide) (by decide)
    (by omega)] at l40
  rw [show BitVec.ofNat 64 7 = w 7 from rfl, w_sll (c := 128) (by decide) (by decide)
    (by omega)] at l38
  refine ⟨n, bp, cap, ⟨⟨c, hh, p, j, ht + pt, authOut_mono (ctx_load C (by decide) k70)
    (ctx_load C (by decide) k68) (ctx_load C (by decide) k30) ho, hs, hk,
    ctx_keep C (by decide) k48 l48, hok', by rw [tupAt_of ho.1 ho.2.1 hd]; exact hcv⟩, l78, l40,
    l38⟩, ctx_keep C (by decide) k58 l58, ctx_keep C (by decide) k60 l60, hbi,
    stored_buf hX hbi hst, hn, e50, e60⟩

end ZesuExec.Fn.DTF
