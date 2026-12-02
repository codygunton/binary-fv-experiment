import ZesuExec.Fn.DTF.AuthExit

/-!
# DTF: growing the tuple buffer and the store's slot (programme plan S7 step 4)

The remap call returns null (`DTF+0x249c`), the old block's address is cleared (`DTF+0x24b8`),
`alloc(0x90 newCap, log2 alignment 4)` (`DTF+0x24bc`, return `DTF+0x24fc`), `memcpy` of the `n`
tuples (`DTF+0x2510`, return `DTF+0x252c`), `free(bp, 0x90 n, 4)` when there was an old block
(return `DTF+0x2560`), the new block becomes the buffer (`DTF+0x1f10`, `DTF+0x1f14`) and the slot
`bp + 0x90 n` is DTF's (`DTF+0x1f28`'s `SlotOk`). Tools: `alloc_pre_dtf`, `free_pre_dtf`,
`keptOn`, `app_on`, `blk_facts`, `buf_slot`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-! ## Small tools -/

/-- A leaf without obligations. -/
theorem noObl {d : CutData} {l : Leaf} (h : l.obligs = []) :
    ∀ (σ : Sig) m, (mkCut d).A σ m → (∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) →
      ∀ o ∈ l.obligs, o.holds (envOf d.shape σ m) := by
  intro _ _ _ _ o ho
  rw [h] at ho
  cases ho

theorem var_reg {sh : Shape} {σ : Sig} {m : Machine} {i : Nat} (hi : i < 32) :
    (Sym.var i).eval (envOf sh σ m) = m.reg (Fin.ofNat 32 i) := by
  simp [Sym.eval, envOf, hi]

/-- The register a leaf sets, as its symbolic state says. -/
theorem ctx_regv {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {i : Nat} (hi : i < 32) {s : Sym} (h : l.S.reg i = s) :
    m'.reg (Fin.ofNat 32 i) = s.eval (envOf d.shape σ m) := by
  rw [reg_eval C.hm' hi, h]

theorem w_add_mul (a b : Nat) : w a + w b = w (a + b) := by
  simp only [w]; rw [← BitVec.ofNat_add]

/-- `alloc`'s precondition at a DTF call: the live list's heap, the size, the alignment, DTF's
stack below `sp`. -/
theorem alloc_pre_dtf {σ : Sig} {m : Machine} (hc : Common σ m) (hsp : m.reg 2 = σ.fr + w 0)
    (hra : RetAligned m) {L X : List (Word × Nat)} (hlive : Live σ m L X)
    (h0 : 0 < (m.reg 11).toNat) (h63 : (m.reg 11).toNat < 2 ^ 63) (h4 : (m.reg 12).toNat ≤ 4) :
    allocPre σ.A L m := by
  have hpre := hc.2.1
  refine ⟨hlive.1, h0, h63, h4, stack16 hc hsp, hra, fun a ha hP => ?_⟩
  rw [hsp] at ha
  have e2 := below_fr_toNat hpre
  have hsp' := pre_sp hpre
  have hfr := fr_toNat hpre
  unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
  exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
    ha).2 (priv_sub hpre hlive hP)

/-- `free`'s precondition at a DTF call. The block is one of DTF's (`X`), so in the entry `Priv`;
the callee frame is DTF's stack, which avoids it. -/
theorem free_pre_dtf {σ : Sig} {m : Machine} (hc : Common σ m) (hsp : m.reg 2 = σ.fr + w 0)
    (hra : RetAligned m) {L X : List (Word × Nat)} (hlive : Live σ m L X)
    (hmem : (m.reg 11, (m.reg 12).toNat) ∈ X)
    (h0 : 0 < (m.reg 12).toNat) (h63 : (m.reg 12).toNat < 2 ^ 63) (h4 : (m.reg 13).toNat ≤ 4)
    (h8 : 8 < (m.reg 12).toNat) :
    freePre σ.A L m := by
  have hpre := hc.2.1
  have hst : ∀ a, InRange (m.reg 2 - 16) 16 a → ¬ σ.A.Priv σ.g.L a := fun a ha => by
    rw [hsp] at ha
    have e2 := below_fr_toNat hpre
    have hsp' := pre_sp hpre
    have hfr := fr_toNat hpre
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
      ha).2
  exact ⟨hlive.1, hlive.2.1.symm.subset (List.mem_append_right _ hmem), h0, h63, h4, .inr h8,
    stack16 hc hsp, hra, fun a ha hP => hst a ha (priv_sub hpre hlive hP),
    fun a ha hb => hst a ha ((hlive.2.2 _ hmem).2.2 a hb)⟩

/-- The plain source's `Extra` at `pc`, with its live list and its buffer rows over the same
blocks. -/
theorem src_extra {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hpc : d.pc ≠ entry) (hs : d.site = none) (hA : (mkCut d).A σ m) {pc : Nat} (h : d.pc = pc) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ Extra pc σ m Xl ∧ SrcHeap d σ m Xo := by
  rw [← h]; exact extra_heap C hpc hs hA

/-- One of DTF's blocks: nonempty, in RAM, present. -/
theorem blk_facts {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X)
    {b : Word × Nat} (hb : b ∈ X) : 0 < b.2 ∧ RamRange b.1 b.2 ∧ Present m b.1 b.2 :=
  ⟨(hlive.2.2 b hb).1, (hlive.2.2 b hb).2.1,
    ((σ.A.live_ok L m hlive.1).2 b (hlive.2.1.symm.subset (List.mem_append_right _ hb))).2⟩

/-! ## The stored tuples across calls -/

/-- The stored tuples survive a step whose writes `R` miss them. -/
theorem stored_so {σ : Sig} {mc m : Machine} {R : Word → Prop} (hso : SameOutside R mc m)
    {bp : Word} {n : Nat} (hR : ∀ j < 0x90 * n, ¬ R (bp + BitVec.ofNat 64 j))
    (hs : Stored σ mc bp n) : Stored σ m bp n :=
  stored_xfer (fun j hj => hso _ (hR j hj)) hs

/-- The stored tuples of a buffer block survive a step whose writes miss the block. -/
theorem stored_blk {σ : Sig} {mc m : Machine} {X : List (Word × Nat)} (hX : BlkKept X mc m)
    {bp : Word} {n k : Nat} (hb : 0 < n → (bp, k) ∈ X) (hk : n * 0x90 ≤ k)
    (hs : Stored σ mc bp n) : Stored σ m bp n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m bp
  exact stored_xfer (fun j hj => hX _ (hb hpos) j (by simp only; omega)) hs

/-- A byte of a block of `X`, `j` bytes in. -/
theorem blk_byte {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X)
    {b : Word × Nat} (hb : b ∈ X) {j : Nat} (hj : j < b.2) :
    InRange b.1 b.2 (b.1 + BitVec.ofNat 64 j) ∧ (b.1 + BitVec.ofNat 64 j).toNat = b.1.toNat + j := by
  have hram := (hlive.2.2 b hb).2.1
  unfold RamRange Layout.ramHi at hram
  have e : (b.1 + BitVec.ofNat 64 j).toNat = b.1.toNat + j := toNat_add_ofNat (by omega)
  exact ⟨by simp only [InRange, e]; omega, e⟩

/-- The 16 bytes below `sp = fr` at a call are not the allocator's memory. -/
theorem stack16_not_gpriv {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc : Machine}
    (hsite : SiteA s r σ x mc) (h2 : regFr s 2 = some 0) {a : Word}
    (h : InRange (mc.reg 2 - 16) 16 a) : ¬ σ.A.Priv σ.g.L a := by
  have hpre := hsite.2.1.2.1
  have r2 := sp_fr hsite h2
  have e2 := below_fr_toNat hpre
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  rw [r2] at h
  unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
  exact (stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega)
    h).2

/-- The loop's blocks keep their bytes across a call writing its stack and the allocator's memory
(`remap`, `alloc`). -/
theorem blk_call {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hsite : SiteA s r σ x mc) (h2 : regFr s 2 = some 0) {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ mc L (Xo ++ Xl)) {R : Word → Prop} (hso : SameOutside R mc m)
    (hR : ∀ a, R a → σ.A.Priv L a ∨ InRange (mc.reg 2 - 16) 16 a) : BlkKept Xl mc m :=
  blk_of_so hlive (fun _ hb => List.mem_append_right _ hb) hso fun b hb a ha hr =>
    (hR a hr).elim (blk_not_priv hlive (List.mem_append_right _ hb) ha)
      fun h => stack16_not_gpriv hsite h2 h (blk_gpriv hlive (List.mem_append_right _ hb) ha)

/-- The stored tuples of block `(bp, k)` survive `free` of a block apart from them. -/
theorem stored_free {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hsite : SiteA s r σ x mc) (h2 : regFr s 2 = some 0) {L X : List (Word × Nat)}
    (hlive : Live σ mc L X) (hq : freePost σ.A L mc m) {bp : Word} {n k : Nat}
    (hb : 0 < n → (bp, k) ∈ X) (hk : n * 0x90 ≤ k)
    (hap : 0 < n → Apart bp (n * 0x90) (mc.reg 11) (mc.reg 12).toNat)
    (hs : Stored σ mc bp n) : Stored σ m bp n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m bp
  obtain ⟨-, hso, -⟩ := hq
  refine stored_so hso (fun j hj hr => ?_) hs
  obtain ⟨hin, e⟩ := blk_byte hlive (hb hpos) (j := j) (by simp only; omega)
  rcases hr with h | h | h
  · exact blk_not_priv hlive (hb hpos) hin h
  · have := hap hpos
    simp only [InRange, e] at h
    unfold Apart at this
    omega
  · exact stack16_not_gpriv hsite h2 h (blk_gpriv hlive (hb hpos) hin)

/-- The stored tuples of block `(bp, k)` survive `memcpy` into a range apart from them. -/
theorem stored_memcpy {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : MemcpyPost mc m)
    {L X : List (Word × Nat)} (hlive : Live σ mc L X) {bp : Word} {n k : Nat}
    (hb : 0 < n → (bp, k) ∈ X) (hk : n * 0x90 ≤ k)
    (hap : 0 < n → Apart bp (n * 0x90) (mc.reg 10) (mc.reg 12).toNat)
    (hs : Stored σ mc bp n) : Stored σ m bp n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m bp
  have hq' : ziskMemcpy mc = some m := hq
  refine stored_xfer (fun j hj => memcpy_out hq' (fun h => ?_) (fun h => ?_)) hs
  · obtain ⟨-, e⟩ := blk_byte hlive (hb hpos) (j := j) (by simp only; omega)
    have := hap hpos
    simp only [InRange, e] at h
    unfold Apart at this
    omega
  · obtain ⟨hin, -⟩ := blk_byte hlive (hb hpos) (j := j) (by simp only; omega)
    exact (scratch_R hc.2.1 h).2.1 (blk_gpriv hlive (hb hpos) hin)

/-- `memcpy` of the `n` tuples at `src` (block `(src, k)`) to `dst` (block `(dst, k')`), the ranges
apart: the tuples stored at `dst`. -/
theorem stored_copy {σ : Sig} {mc m : Machine} (hc : Common σ mc) (hq : MemcpyPost mc m)
    {L X : List (Word × Nat)} (hlive : Live σ mc L X) {n k k' : Nat} {src dst : Word}
    (h10 : mc.reg 10 = dst) (h11 : mc.reg 11 = src) (h12 : (mc.reg 12).toNat = n * 0x90)
    (hsX : 0 < n → (src, k) ∈ X) (hk : n * 0x90 ≤ k) (hdX : 0 < n → (dst, k') ∈ X)
    (hk' : n * 0x90 ≤ k') (hap : 0 < n → Apart dst (n * 0x90) src (n * 0x90))
    (hs : Stored σ mc src n) : Stored σ m dst n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; exact stored_zero σ m dst
  have hq' : ziskMemcpy mc = some m := hq
  have hrs := (hlive.2.2 _ (hsX hpos)).2.1
  have hrd := (hlive.2.2 _ (hdX hpos)).2.1
  simp only at hrs hrd
  unfold RamRange Layout.ramHi at hrs hrd
  have ha := hap hpos
  unfold Apart at ha
  have hne : mc.reg 10 ≠ mc.reg 11 := by
    rw [h10, h11]; intro he; rw [he] at ha; omega
  refine stored_xfer (fun j hj => ?_) hs
  rw [← h10, ← h11]
  refine memcpy_dst hq' (by omega) hne (by rw [h10, h12]; omega) (by rw [h11, h12]; omega)
    fun h => ?_
  obtain ⟨hin, -⟩ := blk_byte hlive (hsX hpos) (j := j) (by simp only; omega)
  rw [h11] at h
  exact (scratch_R hc.2.1 h).2.1 (blk_gpriv hlive (hsX hpos) hin)

/-- The block added last to DTF's blocks is apart from every earlier one. -/
theorem apart_last {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)} {b : Word × Nat}
    (hlive : Live σ m L (Xo ++ (Xl ++ [b]))) {a : Word × Nat} (ha : a ∈ Xl) :
    Apart b.1 b.2 a.1 a.2 := by
  have hp := live_pairwise hlive
  rw [← List.append_assoc] at hp
  have := (List.pairwise_append.mp hp).2.2 a (List.mem_append_right _ ha) b
    (List.mem_singleton_self _)
  unfold Apart
  omega
/-! ## Frame words a leaf keeps -/

/-- The leaf keeps the frame words `os`. -/
def keptOn (d : CutData) (l : Leaf) (os : List Nat) : Bool :=
  os.all fun o => decide (o + 8 ≤ frameBytes) && (Loc.slot o).sym l.S == (Loc.slot o).sym d.shape.S

theorem ctx_keptOn {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {os : List Nat} (h : keptOn d l os = true) :
    ∀ o ∈ os, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8 := by
  intro o ho
  have h' := List.all_eq_true.mp h o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ctx_load C h'.1 h'.2

/-- The frame words `AuthApp` names. -/
def appSlots : List Nat := [0x70, 0x68, 0x30, 0x48, 0x78, 0x40, 0x38] ++ curSlots

theorem app_on {σ : Sig} {m m' : Machine}
    (h : ∀ o ∈ appSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hr : SKeep m m')
    {n : Nat} (ha : AuthApp σ m n) : AuthApp σ m' n := by
  obtain ⟨⟨c, hh, p, j, k, ho, hs, hk, l48, hok, hv⟩, l78, l40, l38⟩ := ha
  have e : ∀ o ∈ appSlots, ∀ {v : Word}, m.load (σ.fr + w o) 8 = some v →
      m'.load (σ.fr + w o) 8 = some v := fun o ho _ hv => by rw [h o ho]; exact hv
  exact ⟨⟨c, hh, p, j, k, authOut_mono (h _ (by decide)) (h _ (by decide)) (h _ (by decide)) ho,
    hs, hk, e _ (by decide) l48, hok, curV_keep (fun o ho => h o (List.mem_append_right _ ho)) hr hv⟩,
    e _ (by decide) l78, e _ (by decide) l40, e _ (by decide) l38⟩

theorem cap_word {σ : Sig} {m : Machine} {n : Nat} {cap : Word}
    (h1 : m.load (σ.fr + w 0x60) 8 = some cap) (h2 : m.load (σ.fr + w 0x60) 8 = some (w n))
    (hn : n < 2 ^ 32) : cap.toNat = n := by
  rw [h1, Option.some.injEq] at h2
  subst h2
  simp only [w, BitVec.toNat_ofNat]; omega

theorem app_n {σ : Sig} {m : Machine} {n : Nat} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4)
    (ha : AuthApp σ m n) : n < 2 ^ 32 := by
  obtain ⟨⟨c, hh, p, j, k, ho, -⟩, -⟩ := ha
  exact (out_n hpre h4 ho).2.2

/-! ## After the remap call (`DTF+0x249c`): null, the buffer still full -/

theorem remap_ret {σ : Sig} {m : Machine} (hA : (mkCut (table[138]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[138]!) σ m Xo ∧ (∃ n, AuthGrow σ m Xl n) ∧
      m.reg 10 = 0 := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 138) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 138) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inl (by decide)) hsite
    hpost hlive hix hb
  rw [show (table[138]!).pc = addr% DTF + 0x249c by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hg⟩ := hsx
  have hkd : (siteAt 138).kind = .remap := by decide
  have hSF : (siteAt 138).kind.SiteFine (siteAt 138) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hq : F0.Post mc m := by have := hpost.1; rw [hkd] at this; exact this
  have hSF' : Kind.SiteFine .remap (siteAt 138) = true := by rw [← hkd]; exact hSF
  have hX := blk_call hsite (by decide) hlive hq.2.2 fun a h => .inr h
  exact ⟨L, Xo, Xl, remap_live hSF' hsite hq hpost.2 hlive, hsh,
    ⟨n, grow_lk hk (ret_sKeep (ret_common hSF hsite hpost).1) hX hg⟩, hq.2.1⟩

theorem DTF.leaf_249c_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[138]! (((DTF.plan img).leaves addr% DTF + 0x249c)[0]!) := by
  intro img
  refine leaf_at_xo (table[138]!) (table[139]!) ((leavesAt addr% DTF + 0x249c)[0]!) (by decide)
    (DTF.cut_249c img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hsh, ⟨n, hg⟩, h10⟩ := remap_ret hA
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[139]!).rest) (by decide)) (by decide)⟩
  rw [show (table[139]!).pc = addr% DTF + 0x24b8 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  refine ⟨⟨n, grow_lk (ctx_lowKeep C (by decide)) (ctx_sKeep C (by decide)) (ctx_blk C hlive) hg⟩,
    ?_⟩
  rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_reg C (i' := 10) (by decide) (by decide)
    (by decide)]
  exact h10

/-- F0 returned null: the non-null branch is vacuous. -/
theorem DTF.leaf_249c_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[138]! (((DTF.plan img).leaves addr% DTF + 0x249c)[1]!) := by
  intro img
  refine leaf_at_xo (table[138]!) (table[140]!) ((leavesAt addr% DTF + 0x249c)[1]!) (by decide)
    (DTF.cut_249c img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide)
    fun σ m m' hA hc C => ?_
  obtain ⟨-, -, -, -, -, -, h10⟩ := remap_ret hA
  have hne := hc _ (show SBool.ne (.var 10) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, var_reg (show 10 < 32 by decide), Sym.eval_lit] at hne
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, h10] at hne
  exact absurd hne (by decide)

/-! ## `DTF+0x24b8`, `DTF+0x24bc`: the old block's address cleared, the allocation -/

theorem DTF.leaf_24b8_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[139]! (((DTF.plan img).leaves addr% DTF + 0x24b8)[0]!) := by
  intro img
  refine leaf_at_xo (table[139]!) (table[140]!) ((leavesAt addr% DTF + 0x24b8)[0]!) (by decide)
    (DTF.cut_24b8 img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[139]!).pc = addr% DTF + 0x24b8 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨⟨n, hg⟩, h10⟩ := hx
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[140]!).rest) (by decide)) (by decide)⟩
  rw [show (table[140]!).pc = addr% DTF + 0x24bc by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  refine ⟨⟨n, grow_lk (ctx_lowKeep C (by decide)) (ctx_sKeep C (by decide)) (ctx_blk C hlive) hg⟩,
    ?_⟩
  rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_reg C (i' := 10) (by decide) (by decide)
    (by decide)]
  exact h10

theorem grow_29c8 {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hd : d = table[140]!) (hA : (mkCut d).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap d σ m Xo ∧ (∃ n, AuthGrow σ m Xl n) ∧
      m.reg 10 = 0 := by
  subst hd
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[140]!).pc = addr% DTF + 0x24bc by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  exact ⟨L, Xo, Xl, hlive, hsh, hx⟩

theorem DTF.leaf_24bc_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[140]! (((DTF.plan img).leaves addr% DTF + 0x24bc)[0]!) := by
  intro img
  refine leaf_at_xo (table[140]!) (table[122]!) ((leavesAt addr% DTF + 0x24bc)[0]!) (by decide)
    (DTF.cut_24bc img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide)
    fun σ m m' hA hc C => ?_
  obtain ⟨-, -, -, -, -, -, h10⟩ := grow_29c8 C rfl hA
  have hne := hc _ (show SBool.ne (.var 10) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, var_reg (show 10 < 32 by decide), Sym.eval_lit] at hne
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, h10] at hne
  exact absurd hne (by decide)

/-- The new block's size `128 newCap + 16 newCap = 0x90 newCap` (no wrap). -/
theorem grow_size {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {Xl : List (Word × Nat)} {n : Nat} (hg : AuthGrow σ m Xl n) (h4 : σ.t = 4)
    (i16 : (Loc.slot 0x10).sym d.shape.S = .init 0 0x10 8)
    (i24 : (Loc.slot 0x18).sym d.shape.S = .init 0 0x18 8) :
    (Sym.bin .add (.init 0 0x10 8) (.init 0 0x18 8)).eval (envOf d.shape σ m) =
      w (newCap n * 0x90) ∧ 0 < newCap n * 0x90 ∧ newCap n * 0x90 < 2 ^ 63 := by
  obtain ⟨⟨⟨c, hh, p, j, k, ho, -⟩, -⟩, -, -, -, l10, l18, -⟩ := hg
  obtain ⟨-, -, hn⟩ := out_n C.F.common.2.1 h4 ho
  have hcl := newCap_lt hn
  rw [Sym.eval_bin, src_init C (by decide) i16, src_init C (by decide) i24, wordAt_of_load l10,
    wordAt_of_load l18]
  refine ⟨?_, by unfold newCap; omega, by omega⟩
  simp only [BinOp.eval, w]
  rw [← BitVec.ofNat_add]
  congr 1
  omega

/-- The size is never 0: the zero-size branch is vacuous. -/
theorem DTF.leaf_24bc_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[140]! (((DTF.plan img).leaves addr% DTF + 0x24bc)[1]!) := by
  intro img
  refine leaf_at_xo (table[140]!) (table[142]!) ((leavesAt addr% DTF + 0x24bc)[1]!) (by decide)
    (DTF.cut_24bc img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide)
    fun σ m m' hA hc C => ?_
  obtain ⟨L, Xo, Xl, -, -, ⟨n, hg⟩, -⟩ := grow_29c8 C rfl hA
  obtain ⟨e, h0, h63⟩ := grow_size C hg (arm4 C.F.arms (by decide)) (by decide) (by decide)
  have heq := hc _
    (show SBool.eq (.bin .add (.init 0 16 8) (.init 0 24 8)) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, e, Sym.eval_lit, beq_iff_eq] at heq
  have := congrArg BitVec.toNat heq
  have h64 : newCap n * 0x90 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt h64] at this
  exact absurd this (Nat.pos_iff_ne_zero.mp h0)

/-- The allocation of the new block (`DTF+0x24bc`, leaf 2; return `DTF+0x24fc`): size
`0x90 newCap`, log2 alignment 4. -/
theorem DTF.leaf_24bc_2 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[140]! (((DTF.plan img).leaves addr% DTF + 0x24bc)[2]!) := by
  intro img
  refine leaf_call_xo (table[140]!) (table[141]!) (siteAt 141) ((leavesAt addr% DTF + 0x24bc)[2]!)
    allocEntry (by decide) (DTF.cut_24bc img) (by decide) (by decide) (noObl (by decide))
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  obtain ⟨L, Xo, Xl, hlive, hsh, ⟨n, hg⟩, -⟩ := grow_29c8 C rfl hA
  obtain ⟨e, h0, h63⟩ := grow_size C hg (arm4 C.F.arms (by decide)) (by decide) (by decide)
  have hg' := grow_lk (ctx_lowKeep C (by decide)) (ctx_sKeep C (by decide)) (ctx_blk C hlive) hg
  have hlive' := (heap_leaf C hlive).1
  have r11 : m'.reg 11 = w (newCap n * 0x90) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.init 0 16 8) (.init 0 24 8)) (by decide)]
    exact e
  have r12 : m'.reg 12 = w 4 := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide) (s := .lit 4)
      (by decide)]
    rfl
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 (2, .fr 0) (by decide) _ rfl
  obtain ⟨bp, cap, l58, l60, ⟨-, -, hmem⟩, -⟩ := hg'.2.1
  have hsz : (m'.reg 11).toNat = newCap n * 0x90 := by
    rw [r11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hsx : SiteX (table[141]!).pc σ m' Xl := by
    rw [show (table[141]!).pc = addr% DTF + 0x24fc by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    exact ⟨n, hg', r11, bp, cap, l58, l60, hmem⟩
  have hidxT : IdxT (table[140]!) σ m (siteAt 141).kind (table[141]!).pc (L, [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive', ?_, hsx, .inl hsh⟩ <;>
      rw [show (siteAt 141).kind = .alloc by decide]
    · exact alloc_pre_dtf CF.common hsp CF.aligned hlive' (by omega) (by omega)
        (by rw [r12]; decide)
    · rfl
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 141) (table[141]!).pc σ (L, [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_list_budget C (by decide) hsite hpost (by decide) (o := 0x68) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide)

/-! ## The new block (`DTF+0x24fc` on) -/

/-- After a non-null allocation (`DTF+0x24fc`): the new block beside (and apart from) the old one,
which holds the `n` tuples, both blocks of the loop's `Xl`. -/
theorem alloc_ret {σ : Sig} {m : Machine} (hA : (mkCut (table[141]!)).A σ m)
    (hnz : m.reg 10 ≠ 0) :
    ∃ n, AuthApp σ m n ∧ ∃ bp, m.load (σ.fr + w 0x58) 8 = some bp ∧
      m.load (σ.fr + w 0x60) 8 = some (w n) ∧ m.load (σ.fr + w 0x08) 8 = some (w (newCap n)) ∧
      ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[141]!) σ m Xo ∧
        (m.reg 10, newCap n * 0x90) ∈ Xl ∧ (0 < n → (bp, n * 0x90) ∈ Xl) ∧ Stored σ m bp n ∧
        (0 < n → Apart (m.reg 10) (newCap n * 0x90) bp (n * 0x90)) := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 141) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 141) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inl (by decide)) hsite
    hpost hlive hix hb
  rw [show (table[141]!).pc = addr% DTF + 0x24fc by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hg, r11, bp, cap, l58, l60c, hmem⟩ := hsx
  have hkd : (siteAt 141).kind = .alloc := by decide
  have hSF : (siteAt 141).kind.SiteFine (siteAt 141) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hr := ret_sKeep (ret_common hSF hsite hpost).1
  have hq : allocPost σ.A x.1 mc m := by have := hpost.1; rw [hkd] at this; exact this
  rw [hkd] at hix
  have hL : x.1 = L := hix
  rw [hL] at hq
  have hpre := hsite.2.1.2.1
  have h4 : σ.t = 4 := arm4 hsite.2.2.2.1 (by decide)
  have hn := app_n hpre h4 hg.1
  have hcl := newCap_lt hn
  have hsz : (mc.reg 11).toNat = newCap n * 0x90 := by
    rw [r11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hcap := cap_word l60c hg.2.2.1 hn
  have hX := blk_call hsite (by decide) hlive hq.2.1 fun a h => h
  obtain ⟨bp', cap', l58', l60', hbi, hst⟩ := hg.2.1
  rw [l58, Option.some.injEq] at l58'
  subst l58'
  have hcap' := cap_word l60' hg.2.2.1 hn
  have hst' : Stored σ m bp n :=
    stored_blk hX (k := cap'.toNat * 0x90) (fun h => hbi.2.2 (by omega)) (by omega) hst
  obtain ⟨-, -, hnew⟩ := hq
  rcases hnew with ⟨h0, -⟩ | ⟨-, hheap, hram, -, -, -⟩
  · exact absurd h0 hnz
  rw [hsz] at hheap hram
  have hliveM : Live σ m (L ++ [(m.reg 10, newCap n * 0x90)])
      (Xo ++ (Xl ++ [(m.reg 10, newCap n * 0x90)])) :=
    live_assoc (live_ext hpre hlive (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact ⟨by unfold newCap; omega, hram⟩)
      (List.Perm.refl _) hheap)
  refine ⟨n, app_lk hk hr hg.1, bp, lk hk (by decide) l58, lk hk (by decide) hg.2.2.1,
    lk hk (by decide) hg.2.2.2.1, _, _, _, hliveM, hsh,
    List.mem_append_right _ (List.mem_singleton_self _),
    fun hn0 => List.mem_append_left _ (by rw [← hcap]; exact hmem (by omega)), hst',
    fun hn0 => apart_last hliveM (a := (bp, n * 0x90)) (by rw [← hcap]; exact hmem (by omega))⟩

theorem DTF.leaf_24fc_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[141]! (((DTF.plan img).leaves addr% DTF + 0x24fc)[0]!) := by
  intro img
  refine leaf_at_xo (table[141]!) (table[142]!) ((leavesAt addr% DTF + 0x24fc)[0]!) (by decide)
    (DTF.cut_24fc img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have hne := hc _ (show SBool.ne (.var 10) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, var_reg (show 10 < 32 by decide), Sym.eval_lit, bne_iff_ne,
    ne_eq] at hne
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl] at hne
  obtain ⟨n, ha, bp, l58, l60, l08, L, Xo, Xl, hlive, hsh, hnew, hold, hst, hap⟩ := alloc_ret hA hne
  have hk := ctx_keptOn C (os := appSlots ++ [0x58, 0x60, 0x08]) (by decide)
  have e : ∀ o ∈ appSlots ++ [0x58, 0x60, 0x08], ∀ {v : Word}, m.load (σ.fr + w o) 8 = some v →
      m'.load (σ.fr + w o) 8 = some v := fun o ho _ hv => by rw [hk o ho]; exact hv
  have l50 := ctx_word C (o := 0x50) (s := .var 10) (by decide) (by decide)
  rw [var_reg (by decide)] at l50
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[142]!).rest) (by decide)) (by decide)⟩
  rw [show (table[142]!).pc = addr% DTF + 0x2510 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨n, app_on (fun o ho => hk o (List.mem_append_left _ ho)) (ctx_sKeep C (by decide)) ha,
    bp, m.reg 10, e _ (by decide) l58, e _ (by decide) l60, e _ (by decide) l08, l50, hnew, hold,
    stored_blk (ctx_blk C hlive) hold (Nat.le_refl _) hst, hap⟩

/-- The copy of the `n` tuples into the new block (`DTF+0x2510`; return `DTF+0x252c`). -/
theorem DTF.leaf_2510_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[142]! (((DTF.plan img).leaves addr% DTF + 0x2510)[0]!) := by
  intro img
  refine leaf_call_xo (table[142]!) (table[143]!) (siteAt 143) ((leavesAt addr% DTF + 0x2510)[0]!)
    Layout.memcpyEntry (by decide) (DTF.cut_2510 img) (by decide) (by decide) (noObl (by decide))
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[142]!).pc = addr% DTF + 0x2510 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨n, hn⟩ := hx
  have hpre := C.F.common.2.1
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hn' := new_lk (ctx_lowKeep C (by decide)) (ctx_sKeep C (by decide)) (ctx_blk C hlive) hn
  obtain ⟨ha, bp, newp, l58, l60, l08, l50, hnew, hold, -, -⟩ := hn
  have hn32 := app_n hpre h4 ha
  have hcl := newCap_lt hn32
  obtain ⟨-, -, l40, l38⟩ := ha
  have r10 : m'.reg 10 = newp := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_regv C (by decide)
      (s := .init 0 80 8) (by decide), src_init C (by decide) (by decide), wordAt_of_load l50]
  have r11 : m'.reg 11 = bp := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
      (s := .init 0 88 8) (by decide), src_init C (by decide) (by decide), wordAt_of_load l58]
  have r12 : m'.reg 12 = w (n * 0x90) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.init 0 56 8) (.init 0 64 8)) (by decide), Sym.eval_bin,
      src_init C (by decide) (by decide), src_init C (by decide) (by decide), wordAt_of_load l38,
      wordAt_of_load l40]
    simp only [BinOp.eval]
    rw [w_add_mul]
    congr 1; omega
  have hlive' := (heap_leaf C hlive).1
  have hlen : (m'.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  obtain ⟨-, hramN, hpresN⟩ := blk_facts hlive' (List.mem_append_right _ hnew)
  simp only at hramN hpresN
  unfold RamRange Layout.ramHi at hramN
  have hscr : Present m' TX.scratch 8 := CF.common.2.2.2.2.2.2.1
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  have hsx : SiteX (table[143]!).pc σ m' Xl := by
    rw [show (table[143]!).pc = addr% DTF + 0x252c by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    refine ⟨n, hn', ?_, ?_, r12⟩
    · rw [r10]
      exact (ctx_keptOn C (os := [0x50]) (by decide) _ (by decide)).trans l50
    · rw [r11]
      exact (ctx_keptOn C (os := [0x58]) (by decide) _ (by decide)).trans l58
  have hidxT : IdxT (table[142]!) σ m (siteAt 143).kind (table[143]!).pc ([], [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive', ?_, hsx, .inl hsh⟩ <;>
      rw [show (siteAt 143).kind = .memcpy by decide]
    · refine memcpy_pre_gen CF.aligned hscr fun hpos => ?_
      rw [hlen] at hpos ⊢
      obtain ⟨-, hramO, hpresO⟩ := blk_facts hlive' (List.mem_append_right _ (hold (by omega)))
      simp only at hramO hpresO
      rw [r10, r11]
      refine ⟨?_, hpresO, ⟨hramN.1, by unfold Layout.ramHi; omega⟩, fun j hj => hpresN j (by omega)⟩
      unfold RamRange at hramO
      simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact .inr hramO
    · refine .inr ⟨(newp, newCap n * 0x90), hnew, fun j hj => ?_⟩
      rw [hlen] at hj
      rw [r10]
      simp only [InRange]
      rw [toNat_add_ofNat (by omega)]
      omega
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 143) (table[143]!).pc σ ([], [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_list_budget C (by decide) hsite hpost (by decide) (o := 0x68) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide)

/-- After the copy (`DTF+0x252c`): the new block, beside the old one, holding the `n` tuples. -/
theorem memcpy_ret {σ : Sig} {m : Machine} (hA : (mkCut (table[143]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[143]!) σ m Xo ∧ ∃ n, AuthNew σ m Xl n ∧
      ∀ newp, m.load (σ.fr + w 0x50) 8 = some newp → Stored σ m newp n := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 143) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 143) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inr (by decide)) hsite
    hpost hlive hix hb
  rw [show (table[143]!).pc = addr% DTF + 0x252c by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hn, l50, l58r, r12⟩ := hsx
  have hkd : (siteAt 143).kind = .memcpy := by decide
  have hSF : (siteAt 143).kind.SiteFine (siteAt 143) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hr := ret_sKeep (ret_common hSF hsite hpost).1
  have hq : MemcpyPost mc m := by have := hpost.1; rw [hkd] at this; exact this
  have hpre := hsite.2.1.2.1
  have h4 : σ.t = 4 := arm4 hsite.2.2.2.1 (by decide)
  have hn32 := app_n hpre h4 hn.1
  obtain ⟨ha, bp, newp, l58, l60, l08, l50', hnew, hold, hst, hap⟩ := hn
  rw [l50', Option.some.injEq] at l50
  rw [l58, Option.some.injEq] at l58r
  have hlen : (mc.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  have hlive' := memcpy_liveL hsite.2.1 hq hpost.2 hlive fun a ha' => by
    rw [← l50, hlen] at ha'
    exact ⟨_, hlive.2.1.symm.subset (List.mem_append_right _ (List.mem_append_right _ hnew)), by
      simp only [InRange] at ha' ⊢; omega⟩
  have hstO : Stored σ m bp n :=
    stored_memcpy hsite.2.1 hq hlive (k := n * 0x90) (fun h => List.mem_append_right _ (hold h))
      (Nat.le_refl _) (fun h => by
        have := hap h; rw [← l50, hlen]; unfold Apart at this ⊢; omega) hst
  have hstN : Stored σ m newp n :=
    stored_copy hsite.2.1 hq hlive l50.symm l58r.symm hlen (k := n * 0x90)
      (fun h => List.mem_append_right _ (hold h)) (Nat.le_refl _)
      (fun _ => List.mem_append_right _ hnew) hsub
      (fun h => by have := hap h; unfold Apart at this ⊢; omega) hst
  refine ⟨L, Xo, Xl, hlive', hsh, n, ⟨app_lk hk hr ha, bp, newp, lk hk (by decide) l58,
    lk hk (by decide) l60, lk hk (by decide) l08, lk hk (by decide) l50', hnew, hold, hstO, hap⟩,
    fun newp' h' => ?_⟩
  rw [lk hk (by decide) l50', Option.some.injEq] at h'
  rw [← h']; exact hstN

/-- No old block (`cap = 0`, `DTF+0x252c` leaf 0): straight to `DTF+0x2560`. -/
theorem DTF.leaf_252c_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[143]! (((DTF.plan img).leaves addr% DTF + 0x252c)[0]!) := by
  intro img
  refine leaf_at_xo (table[143]!) (table[144]!) ((leavesAt addr% DTF + 0x252c)[0]!) (by decide)
    (DTF.cut_252c img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hn, hstN⟩ := memcpy_ret hA
  obtain ⟨ha, bp, newp, -, -, l08, l50, hnew, -⟩ :=
    new_lk (ctx_lowKeep C (by decide)) (ctx_sKeep C (by decide)) (ctx_blk C hlive) hn
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[144]!).rest) (by decide)) (by decide)⟩
  rw [show (table[144]!).pc = addr% DTF + 0x2560 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  have e50 : m.load (σ.fr + w 0x50) 8 = some newp := by
    rw [← ctx_lowKeep C (by decide) 0x50 (by decide) (by decide)]; exact l50
  exact ⟨n, ha, newp, l08, l50, hnew,
    stored_blk (ctx_blk C hlive) (fun _ => hnew) hsub (hstN newp e50)⟩

/-- The old block back to the allocator (`DTF+0x252c` leaf 1; return `DTF+0x2560`): `free(bp,
0x90 n, log2 alignment 4)`. -/
theorem DTF.leaf_252c_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[143]! (((DTF.plan img).leaves addr% DTF + 0x252c)[1]!) := by
  intro img
  refine leaf_call_xo (table[143]!) (table[144]!) (siteAt 144) ((leavesAt addr% DTF + 0x252c)[1]!)
    freeEntry (by decide) (DTF.cut_252c img) (by decide) (by decide) (noObl (by decide))
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hn, hstN⟩ := memcpy_ret hA
  have hpre := C.F.common.2.1
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hn32 := app_n hpre h4 hn.1
  have hk := ctx_lowKeep C (by decide)
  have hn' := new_lk hk (ctx_sKeep C (by decide)) (ctx_blk C hlive) hn
  obtain ⟨ha, bp, newp, l58m, l60m, l08m, l50m, hnew, hold, -, -⟩ := hn
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  have hstN' := stored_blk (ctx_blk C hlive) (fun _ => hnew) hsub (hstN newp l50m)
  have hlive' := (heap_leaf C hlive).1
  have l58 := lk hk (by decide) l58m
  have l50 := lk hk (by decide) l50m
  have hne := hc _ (show SBool.ne (.init 0 96 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, src_init C (by decide) (show (Loc.slot 96).sym (table[143]!).shape.S =
    .init 0 96 8 by decide), wordAt_of_load l60m, Sym.eval_lit, bne_iff_ne, ne_eq] at hne
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd rfl hne
    · exact h0
  have r11 : m'.reg 11 = bp := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
      (s := .init 0 88 8) (by decide), src_init C (by decide) (by decide), wordAt_of_load l58m]
  have r12 : m'.reg 12 = w (n * 0x90) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.bin .sll (.init 0 96 8) (.lit 7)) (.bin .sll (.init 0 96 8) (.lit 4)))
      (by decide)]
    simp only [Sym.eval_bin, Sym.eval_lit, src_init C (by decide) (show (Loc.slot 96).sym
      (table[143]!).shape.S = .init 0 96 8 by decide), wordAt_of_load l60m, BinOp.eval]
    rw [show BitVec.ofNat 64 7 = w 7 from rfl, show BitVec.ofNat 64 4 = w 4 from rfl,
      w_sll (c := 128) (by decide) (by decide) (by omega),
      w_sll (c := 16) (by decide) (by decide) (by omega), w_add_mul]
    congr 1; omega
  have r13 : m'.reg 13 = w 4 := by
    rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, ctx_regv C (by decide) (s := .lit 4)
      (by decide)]
    rfl
  have hlen : (m'.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 (2, .fr 0) (by decide) _ rfl
  have hmemL : (m'.reg 11, (m'.reg 12).toNat) ∈ Xl := by rw [r11, hlen]; exact hold hn0
  have hsx : SiteX (table[144]!).pc σ m' Xl := by
    rw [show (table[144]!).pc = addr% DTF + 0x2560 by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    exact ⟨n, hn', by rw [r11]; exact l58, r12, newp, l50, hnew, hstN'⟩
  have hidxT : IdxT (table[143]!) σ m (siteAt 144).kind (table[144]!).pc (L, [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive', ?_, hsx, .inl hsh⟩ <;>
      rw [show (siteAt 144).kind = .free by decide]
    · exact free_pre_dtf CF.common hsp CF.aligned hlive' (List.mem_append_right _ hmemL)
        (by omega) (by omega) (by rw [r13]; decide) (by omega)
    · exact ⟨rfl, hmemL⟩
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 144) (table[144]!).pc σ (L, [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_list_budget C (by decide) hsite hpost (by decide) (o := 0x68) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide)

/-- At `DTF+0x2560` (from `DTF+0x252c` without an old block, or after `free`): the new block. -/
theorem newF_2a6c {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hd : d = table[144]!) (hA : (mkCut d).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap d σ m Xo ∧ ∃ n, AuthNewF σ m Xl n := by
  subst hd
  have hne : (table[144]!).pc ≠ entry := by decide
  have hA0 := hA
  simp only [mkCut, if_neg hne, ACut] at hA
  rcases hA with ⟨-, hpa⟩ | ⟨s, hs, mc, x, hsite, hpost⟩
  · obtain ⟨L, Xo, Xl, hlive, hx, hb⟩ := hpa.2.2.2.2.2.1
    rw [show (table[144]!).pc = addr% DTF + 0x2560 by decide] at hx
    simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
    exact ⟨L, Xo, Xl, hlive, ⟨⟨L, Xl, hlive⟩, srcBufs_both_plain (s := siteAt 144) rfl
      (by decide) C.wf C.hm C.hS hb⟩, hx⟩
  have hs' : s = siteAt 144 := by
    show s = ((table[144]!).site).getD default; rw [hs]; rfl
  subst hs'
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh : SrcHeap (table[144]!) σ m Xo := srcBufs_both_ret hs (by decide) (by decide) hsite
    hpost hlive hix hb
  rw [show (table[144]!).pc = addr% DTF + 0x2560 by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hn, l58r, r12, newp, l50, hnew, hstN⟩ := hsx
  have hkd : (siteAt 144).kind = .free := by decide
  have hSF : (siteAt 144).kind.SiteFine (siteAt 144) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hr := ret_sKeep (ret_common hSF hsite hpost).1
  have hq : freePost σ.A x.1 mc m := by have := hpost.1; rw [hkd] at this; exact this
  rw [hkd] at hix
  obtain ⟨hL, hb⟩ : x.1 = L ∧ (mc.reg 11, (mc.reg 12).toNat) ∈ Xl := hix
  rw [hL] at hq
  have hpre := hsite.2.1.2.1
  have h4 : σ.t = 4 := arm4 hsite.2.2.2.1 (by decide)
  have hn32 := app_n hpre h4 hn.1
  have hlen : (mc.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  obtain ⟨ha, bp, newp', l58, -, l08, l50', -, -, -, hap⟩ := hn
  rw [l50, Option.some.injEq] at l50'
  subst l50'
  rw [l58, Option.some.injEq] at l58r
  have hstN' : Stored σ m newp n :=
    stored_free hsite (by decide) hlive hq (k := newCap n * 0x90)
      (fun _ => List.mem_append_right _ hnew) hsub
      (fun h => by have := hap h; rw [← l58r, hlen]; unfold Apart at this ⊢; omega) hstN
  obtain ⟨-, -, hheap, -⟩ := hq
  have hneq : (newp, newCap n * 0x90) ≠ (mc.reg 11, (mc.reg 12).toNat) := by
    rw [hlen]; intro h
    have := congrArg Prod.snd h
    simp only at this
    unfold newCap at this; omega
  exact ⟨_, _, _, live_dropL hlive hb hheap, hsh, n, app_lk hk hr ha, newp, lk hk (by decide) l08,
    lk hk (by decide) l50, List.mem_erase_of_ne hneq |>.mpr hnew, hstN'⟩

/-- The new block becomes the buffer (`DTF+0x2560` → `DTF+0x1f10`): `cap := newCap n`,
`a0 := newp`. -/
theorem DTF.leaf_2560_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[144]! (((DTF.plan img).leaves addr% DTF + 0x2560)[0]!) := by
  intro img
  refine leaf_at_xo (table[144]!) (table[122]!) ((leavesAt addr% DTF + 0x2560)[0]!) (by decide)
    (DTF.cut_2560 img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hsh, n, ha, newp, l08, l50, hnew, hstN⟩ := newF_2a6c C rfl hA
  have hpre := C.F.common.2.1
  have hn32 := app_n hpre (arm4 C.F.arms (by decide)) ha
  have hcl := newCap_lt hn32
  have hk := ctx_keptOn C (os := appSlots) (by decide)
  have l60 := ctx_word C (o := 0x60) (s := .init 0 8 8) (by decide) (by decide)
  rw [src_init C (by decide) (by decide), wordAt_of_load l08] at l60
  have r10 : m'.reg 10 = newp := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_regv C (by decide)
      (s := .init 0 80 8) (by decide), src_init C (by decide) (by decide), wordAt_of_load l50]
  have hc' : (w (newCap n)).toNat = newCap n := by simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[122]!).rest) (by decide)) (by decide)⟩
  rw [show (table[122]!).pc = addr% DTF + 0x1f10 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  have hsub : n * 0x90 ≤ newCap n * 0x90 := Nat.mul_le_mul_right _ (by unfold newCap; omega)
  refine ⟨n, app_on hk (ctx_sKeep C (by decide)) ha, w (newCap n), l60,
    ⟨by rw [hc']; unfold newCap; omega, by rw [hc']; unfold newCap; omega,
      fun _ => by rw [r10, hc']; exact hnew⟩, ?_⟩
  rw [r10]
  exact stored_blk (ctx_blk C hlive) (fun _ => hnew) hsub hstN

/-! ## The store's slot (`DTF+0x1f10`, `DTF+0x1f14`) -/

theorem DTF.leaf_1f10_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[122]! (((DTF.plan img).leaves addr% DTF + 0x1f10)[0]!) := by
  intro img
  refine leaf_at_xo (table[122]!) (table[123]!) ((leavesAt addr% DTF + 0x1f10)[0]!) (by decide)
    (DTF.cut_1f10 img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[122]!).pc = addr% DTF + 0x1f10 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨n, ha, cap, l60, hb, hst⟩ := hx
  have hk := ctx_keptOn C (os := appSlots ++ [0x60]) (by decide)
  have l58 := ctx_word C (o := 0x58) (s := .var 10) (by decide) (by decide)
  rw [var_reg (by decide)] at l58
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[123]!).rest) (by decide)) (by decide)⟩
  rw [show (table[123]!).pc = addr% DTF + 0x1f14 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨n, app_on (fun o ho => hk o (List.mem_append_left _ ho)) (ctx_sKeep C (by decide)) ha, _,
    cap, l58, by rw [hk _ (by decide)]; exact l60, hb,
    stored_blk (ctx_blk C hlive) (k := cap.toNat * 0x90) (fun h => hb.2.2 (by have := hb.1; omega))
      (Nat.mul_le_mul_right _ (by have := hb.1; omega)) hst⟩

/-- The slot `bp + 0x90 n` of the buffer with room for `n + 1` tuples: DTF's, present, inside the
buffer (a block of `Xl`). -/
theorem buf_slot {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) {n : Nat} {bp cap : Word} (hb : BufIs n 1 Xl bp cap)
    {a : Word} (ha : a = bp + w (n * 0x90)) :
    RamRange a 0x90 ∧ Present m a 0x90 ∧ ∀ x, InRange a 0x90 x → σ.A.Priv σ.g.L x := by
  obtain ⟨hn, -, hmem⟩ := hb
  have hm := List.mem_append_right Xo (hmem (by omega))
  obtain ⟨-, hram, hpres⟩ := blk_facts hlive hm
  have hpriv := (hlive.2.2 _ hm).2.2
  simp only at hram hpres hpriv
  unfold RamRange Layout.ramHi at hram
  have hle : n * 0x90 + 0x90 ≤ cap.toNat * 0x90 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn
  have ha' : a.toNat = bp.toNat + n * 0x90 := by
    rw [ha]; exact toNat_add_ofNat (by omega)
  refine ⟨⟨by unfold Layout.ramLo at *; omega, by unfold Layout.ramHi; omega⟩, fun j hj => ?_,
    fun x hx => hpriv x ?_⟩
  · have := hpres (n * 0x90 + j) (by omega)
    rwa [show bp + BitVec.ofNat 64 (n * 0x90 + j) = a + BitVec.ofNat 64 j by
      rw [ha]; simp only [w]; rw [add_add_ofNat]] at this
  · simp only [InRange] at hx ⊢; omega

theorem DTF.leaf_1f14_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[123]! (((DTF.plan img).leaves addr% DTF + 0x1f14)[0]!) := by
  intro img
  refine leaf_at_xo (table[123]!) (table[124]!) ((leavesAt addr% DTF + 0x1f14)[0]!) (by decide)
    (DTF.cut_1f14 img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[123]!).pc = addr% DTF + 0x1f14 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨n, ha, bp, cap, l58, l60, hb, hst⟩ := hx
  have hpre := C.F.common.2.1
  have hn32 := app_n hpre (arm4 C.F.arms (by decide)) ha
  have hk := ctx_lowKeep C (by decide)
  have ha' := app_lk hk (ctx_sKeep C (by decide)) ha
  have hlive' := (heap_leaf C hlive).1
  obtain ⟨-, -, l40, l38⟩ := ha
  have r10 : m'.reg 10 = bp + w (n * 0x90) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.init 0 88 8) (.bin .add (.init 0 56 8) (.init 0 64 8))) (by decide)]
    simp only [Sym.eval_bin, src_init C (by decide) (show (Loc.slot 88).sym (table[123]!).shape.S
      = .init 0 88 8 by decide), src_init C (by decide) (show (Loc.slot 56).sym
      (table[123]!).shape.S = .init 0 56 8 by decide), src_init C (by decide) (show (Loc.slot 64).sym
      (table[123]!).shape.S = .init 0 64 8 by decide), wordAt_of_load l58, wordAt_of_load l38,
      wordAt_of_load l40, BinOp.eval, w_add_mul]
    congr 2; omega
  refine ⟨⟨L, Xo, Xl, hlive', ?_, .inl hsh⟩,
    list_budget C (lenFrom_sound C (rs' := (table[124]!).rest) (by decide)) (by decide)⟩
  rw [show (table[124]!).pc = addr% DTF + 0x1f28 by decide]
  simp only [Extra, if_true]
  exact ⟨buf_slot hlive' hb r10, n, ha', ⟨bp, cap, lk hk (by decide) l58, lk hk (by decide) l60,
    hb, stored_blk (ctx_blk C hlive) (k := cap.toNat * 0x90) (fun h => hb.2.2 (by have := hb.1; omega))
      (Nat.mul_le_mul_right _ (by have := hb.1; omega)) hst⟩, bp, lk hk (by decide) l58, r10⟩

end ZesuExec.Fn.DTF
