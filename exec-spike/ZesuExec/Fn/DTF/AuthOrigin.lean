import ZesuExec.Fn.DTF.AlOrigin

/-!
# DTF: the authorization list's row originates at `toOwnedSlice`'s end (programme plan S7 step 4)

The `.auths 9` row (pointer `S-0x2a8`, count `S-0x2f8`) holds from the leaves that leave
`toOwnedSlice`: after the owned copy (`DTF+0x29d4`) the new block, holding the `n` tuples, moves
from the loop's blocks `Xl` to the result's `Xo` (leaf 1, the call of `free` returning to
`DTF+0x2a08`; leaf 0, no list bytes, to `DTF+0x1de4`); an empty list (`DTF+0x1dd8` leaf 3, the
buffer word `S-0x2a8` nonzero) has no tuples. The other rows are carried.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

def isAuths (b : BufRow) : Bool :=
  match b.v with
  | .auths _ => true
  | _ => false

/-- Every authorization list row of `bs` is item 9's at `S-0x2a8`/`S-0x2f8`, the leaf keeps the
pointer word (the source's own) and sets the count word to `s78`. -/
def authsOrg (d : CutData) (l : Leaf) (bs : List BufRow) (s78 : Sym) : Bool :=
  bs.all fun b => !isAuths b || (b.v == .auths 9 && b.loc == .slot 0xc8 && b.len == .slot 0x78 &&
    (Loc.slot 0xc8).sym l.S == (Loc.slot 0xc8).sym d.shape.S &&
    (Loc.slot 0xc8).sym d.shape.S == .init 0 0xc8 8 && (Loc.slot 0x78).sym l.S == s78)

/-- The rows `bs` at the leaf's end: the carried ones over `Xo` (inside `Xo'`), the authorization
list's from `hrow`. -/
theorem bufs_auths {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {bs : List BufRow} {Xo Xo' : List (Word × Nat)} (hsub : ∀ b ∈ Xo, b ∈ Xo')
    (hcar : BufsOk σ m' Xo (bs.filter fun b => !isAuths b)) {s78 : Sym}
    (horg : authsOrg d l bs s78 = true)
    (hrow : BufVal.At σ m' Xo' (TX.wordAt m (σ.fr + w 0xc8)) (s78.eval (envOf d.shape σ m))
      (.auths 9)) : BufsOk σ m' Xo' bs := by
  intro b hb hg
  cases hab : isAuths b with
  | false => exact bufAt_mono hsub (hcar b (List.mem_filter.mpr ⟨hb, by simp [hab]⟩) hg)
  | true =>
    have h1 := List.all_eq_true.mp horg b hb
    simp only [hab, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨⟨hv, hl⟩, hn⟩, hk⟩, hi⟩, h78⟩ := h1
    rw [hl, hn, hv, loc_word_eval C.wf' C.hm' C.hS' (by decide),
      loc_word_eval C.wf' C.hm' C.hS' (by decide), hk, hi, h78, src_init C (by decide) hi]
    exact hrow

/-- `DTF+0x29d4`'s state: the owned copy made. -/
theorem own_2ee0 {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx (table[154]!) l σ m m')
    (hA : (mkCut (table[154]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[154]!) σ m Xo ∧ ∃ n, AuthOwn σ m Xl n ∧
      ∀ newp, m.load (σ.fr + w 0xc8) 8 = some newp → Stored σ m newp n :=
  memcpy_ret2 hA

/-- The buffer back to the allocator (`DTF+0x29d4` leaf 1; return `DTF+0x2a08`):
`free(bp, 0x90 cap, log2 alignment 4)`; the new block joins the result's blocks with the row. -/
theorem DTF.leaf_29d4_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[154]! (((DTF.plan img).leaves addr% DTF + 0x29d4)[1]!) := by
  intro img
  refine leaf_call_xb (fun b => !isAuths b) (table[154]!) (table[155]!) (siteAt 155)
    ((leavesAt addr% DTF + 0x29d4)[1]!) freeEntry (by decide) (DTF.cut_29d4 img) (by decide) (by decide)
    (by decide) rfl rfl (by decide) fun σ m m' hA hc C CF hcar => ?_
  obtain ⟨L, Xo, Xl, hlive, hsh, n, ho, hstN⟩ := own_2ee0 C hA
  have hpre := C.F.common.2.1
  have hn32 := done_n hpre (arm4 C.F.arms (by decide)) ho.1
  obtain ⟨hd, -, hor⟩ := ho
  have hdc := hd
  obtain ⟨c, hh, p, hl, hs, -, l78, l30, hp, -⟩ := hdc
  have hne := hc _ (show SBool.ne (.init 0 48 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, src_init C (by decide) (show (Loc.slot 48).sym (table[154]!).shape.S =
    .init 0 48 8 by decide), wordAt_of_load l30, Sym.eval_lit, bne_iff_ne, ne_eq] at hne
  have hp0 : p ≠ 0 := fun h0 => hne (by rw [h0])
  have hn0 := hp hp0
  rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, hnew, hold, hap⟩
  · omega
  have hcap := done_cap hd l60
  have hc0 : 0 < cap.toNat := by omega
  have ecap : cap = w cap.toNat := by simp [w]
  have r11 : m'.reg 11 = bp := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
      (s := .init 0 88 8) (by decide), src_init C (by decide) (by decide), wordAt_of_load l58]
  have r12 : m'.reg 12 = w (cap.toNat * 0x90) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.bin .sll (.init 0 96 8) (.lit 7)) (.bin .sll (.init 0 96 8) (.lit 4)))
      (by decide)]
    simp only [Sym.eval_bin, Sym.eval_lit, src_init C (by decide) (show (Loc.slot 96).sym
      (table[154]!).shape.S = .init 0 96 8 by decide), wordAt_of_load l60, BinOp.eval]
    rw [ecap, show BitVec.ofNat 64 7 = w 7 from rfl, show BitVec.ofNat 64 4 = w 4 from rfl,
      w_sll (c := 128) (by decide) (by decide) (by omega),
      w_sll (c := 16) (by decide) (by decide) (by omega), w_add_mul]
    congr 1
    simp only [w, BitVec.toNat_ofNat]
    omega
  have r13 : m'.reg 13 = w 4 := by
    rw [show (13 : Fin 32) = Fin.ofNat 32 13 from rfl, ctx_regv C (by decide) (s := .lit 4)
      (by decide)]
    rfl
  have hlen : (m'.reg 12).toNat = cap.toNat * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  -- the new block moves from `Xl` to `Xo`
  have hap' := hap hc0
  unfold Apart at hap'
  have hne' : (bp, cap.toNat * 0x90) ≠ (newp, n * 0x90) := by
    intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; omega
  have hperm : (Xo ++ Xl).Perm ((Xo ++ [(newp, n * 0x90)]) ++ Xl.erase (newp, n * 0x90)) := by
    rw [List.append_assoc, List.singleton_append]
    exact (List.perm_cons_erase hnew).append_left Xo
  have hlive2 := live_perm (heap_leaf C hlive).1 hperm
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 (2, .fr 0) (by decide) _ rfl
  have hmemL : (m'.reg 11, (m'.reg 12).toNat) ∈ Xl.erase (newp, n * 0x90) := by
    rw [r11, hlen]; exact (List.mem_erase_of_ne hne').mpr (hold hc0)
  have hram := (hlive.2.2 _ (List.mem_append_right _ hnew)).2.1
  simp only at hram
  have hrow : BufVal.At σ m' (Xo ++ [(newp, n * 0x90)]) (TX.wordAt m (σ.fr + w 0xc8))
      ((Sym.init 0 0x78 8).eval (envOf (table[154]!).shape σ m)) (.auths 9) := by
    rw [wordAt_of_load lc8, src_init C (by decide) (by decide), wordAt_of_load l78]
    refine auths_row hl hs
      (stored_blk (ctx_blk C hlive) (k := n * 0x90) (fun _ => hnew) (by omega) (hstN newp lc8))
      fun _ => inBlocks_self (List.mem_append_right _ (List.mem_singleton_self _)) hram
        (by omega)
  have hidx : IdxOk (siteAt 155).kind (table[155]!).pc σ (L, [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo ++ [(newp, n * 0x90)], Xl.erase (newp, n * 0x90), hlive2, ?_,
      siteX_of_no (by decide) _ _ _, bufs_auths C (fun b hb => List.mem_append_left _ hb)
        (hcar Xo hsh) (by decide) hrow⟩ <;>
      rw [show (siteAt 155).kind = .free by decide]
    · exact free_pre_dtf CF.common hsp CF.aligned hlive2 (List.mem_append_right _ hmemL)
        (by omega) (by omega) (by rw [r13]; decide) (by omega)
    · exact ⟨rfl, hmemL⟩
  refine ⟨_, hidx, fun m'' hpost => ?_⟩
  have hsite : SiteA (siteAt 155) (table[155]!).pc σ (L, [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, CF.fields, CF.chk⟩
  exact call_keep_budget C (by decide) hsite hpost (by decide) rfl (by decide)

/-- No list bytes (`DTF+0x29d4` leaf 0, to `DTF+0x1de4`): no tuples, the empty row. -/
theorem DTF.leaf_29d4_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[154]! (((DTF.plan img).leaves addr% DTF + 0x29d4)[0]!) := by
  intro img
  refine leaf_at_xb (fun b => !isAuths b) (table[154]!) (table[117]!) ((leavesAt addr% DTF + 0x29d4)[0]!)
    (by decide) (DTF.cut_29d4 img) (by decide) (by decide) (by decide) rfl (by decide)
    fun σ m m' hA hc C hcar => ?_
  obtain ⟨L, Xo, Xl, hlive, hsh, n, ⟨hd, -⟩, -⟩ := own_2ee0 C hA
  obtain ⟨c, hh, p, hl, hs, hnp, l78, l30, -, -⟩ := hd
  have hz := hc _ (show SBool.eq (.init 0 48 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, src_init C (by decide) (show (Loc.slot 48).sym (table[154]!).shape.S =
    .init 0 48 8 by decide), wordAt_of_load l30, Sym.eval_lit, beq_iff_eq] at hz
  have hpre := C.F.common.2.1
  have hle := authList_le hpre (arm4 C.F.arms (by decide)) hl
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hp0 : p = 0 := by
    have := congrArg BitVec.toNat hz
    simp only [w, BitVec.toNat_ofNat] at this
    omega
  subst hp0
  obtain rfl : n = 0 := by omega
  have hrow : BufVal.At σ m' Xo (TX.wordAt m (σ.fr + w 0xc8))
      ((Sym.init 0 0x78 8).eval (envOf (table[154]!).shape σ m)) (.auths 9) := by
    rw [src_init C (by decide) (by decide), wordAt_of_load l78]
    exact auths_row hl hs (stored_zero _ _ _) fun h => absurd rfl h
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, extra_of_no (by decide) σ m' Xl,
    bufs_auths C (fun b hb => hb) (hcar Xo hsh) (by decide) hrow⟩,
    keep_budget (lenFrom_sound C (rs' := (table[117]!).rest) (by decide)) (by decide)⟩

/-- An empty list (`DTF+0x1dd8` leaf 3, the buffer word nonzero, to `DTF+0x1de4`): no tuples, the
empty row with count `a0 = 0`. -/
theorem DTF.leaf_1dd8_3 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[116]! (((DTF.plan img).leaves addr% DTF + 0x1dd8)[3]!) := by
  intro img
  refine leaf_at_xb (fun b => !isAuths b) (table[116]!) (table[117]!) ((leavesAt addr% DTF + 0x1dd8)[3]!)
    (by decide) (DTF.cut_1dd8 img) (by decide) (by decide) (by decide) rfl (by decide)
    fun σ m m' hA hc C hcar => ?_
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hd, himp⟩ := done_22e4 C hA
  have hnz := hc _ (show SBool.ne (.init 0 200 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, src_init C (by decide) (show (Loc.slot 200).sym (table[116]!).shape.S =
    .init 0 200 8 by decide), Sym.eval_lit, bne_iff_ne, ne_eq] at hnz
  obtain ⟨rfl, r10⟩ := himp hnz
  obtain ⟨c, hh, p, hl, hs, -, -, -, -, -⟩ := hd
  have hp0 : p = 0 := by simp only [skip, Option.some.injEq] at hs; omega
  subst hp0
  have hrow : BufVal.At σ m' Xo (TX.wordAt m (σ.fr + w 0xc8))
      ((Sym.var 10).eval (envOf (table[116]!).shape σ m)) (.auths 9) := by
    rw [var_reg (by decide), show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, r10]
    exact auths_row hl hs (stored_zero _ _ _) fun h => absurd rfl h
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, extra_of_no (by decide) σ m' Xl,
    bufs_auths C (fun b hb => hb) (hcar Xo hsh) (by decide) hrow⟩,
    keep_budget (lenFrom_sound C (rs' := (table[117]!).rest) (by decide)) (by decide)⟩

end ZesuExec.Fn.DTF
