import ZesuExec.Fn.DTF.AuthGrow

/-!
# DTF: the authorization list's `toOwnedSlice` (programme plan S7 step 4)

After the last tuple: the remap call returns null (`DTF+0x2a48`), `DTF+0x1dd8` with `n` tuples
(`AuthDone`; also from an empty list, `DTF+0x17c0` leaf 2): no tuples → the empty slice
(`DTF+0x29c0`), else `alloc(0x90 n, log2 alignment 4)` (return `DTF+0x275c`), `memcpy` of the
tuples into it (`DTF+0x29c0`, return `DTF+0x29d4`), `free(bp, 0x90 cap, 4)` of the buffer (return
`DTF+0x2a08`). Tools: `done_on`, `own_keep`, `keep_budget`, `call_keep_budget`, `size_eval`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-- The frame words `AuthDone` names. -/
def doneSlots : List Nat := [0x78, 0x30, 0x58, 0x60]

theorem done_on {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)}
    (h : ∀ o ∈ doneSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hX : BlkKept Xl m m')
    {n : Nat} (hd : AuthDone σ m Xl n) : AuthDone σ m' Xl n := by
  obtain ⟨c, hh, p, hl, hs, hn, l78, l30, hp, hb, hok⟩ := hd
  exact ⟨c, hh, p, hl, hs, hn, by rw [h _ (by decide)]; exact l78,
    by rw [h _ (by decide)]; exact l30, hp,
    authBuf_mono (h _ (by decide)) (h _ (by decide)) hX hb, hok⟩

theorem done_n {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} {n : Nat}
    (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4) (hd : AuthDone σ m Xl n) : n < 2 ^ 32 := by
  obtain ⟨c, hh, p, hl, -, hn, -⟩ := hd
  have := authList_le hpre h4 hl
  have := len_lt32 hpre
  omega

/-- The buffer holds the `n` tuples: `n ≤ cap`, `cap ≤ 2 n + 1`, for the `cap` at `S-0x310`. -/
theorem done_cap {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} {n : Nat}
    (hd : AuthDone σ m Xl n) {cap : Word}
    (l60 : m.load (σ.fr + w 0x60) 8 = some cap) : n ≤ cap.toNat ∧ cap.toNat ≤ 2 * n + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨bp', cap', -, l60', ⟨hn1, hn2, -⟩, -⟩, -⟩ := hd
  rw [l60, Option.some.injEq] at l60'
  subst l60'
  exact ⟨by omega, by omega⟩

theorem own_keep {σ : Sig} {m m' : Machine} (h : LowKeep σ m m') {Xl : List (Word × Nat)}
    (hX : BlkKept Xl m m') (h25 : m'.reg 25 = m.reg 25) {n : Nat} (ho : AuthOwn σ m Xl n) :
    AuthOwn σ m' Xl n := by
  obtain ⟨hd, r25, hor⟩ := ho
  refine ⟨done_lk h hX hd, h25.trans r25, ?_⟩
  rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, h1, h2, h3⟩
  · exact .inl h0
  · exact .inr ⟨bp, cap, newp, lk h (by decide) l58, lk h (by decide) l60, lk h (by decide) lc8,
      h1, h2, h3⟩

/-- A target without an inner budget whose constant drops by the steps (`budgetKeep`). -/
theorem keep_budget {d d' : CutData} {l : Leaf} {σ : Sig} {m m' : Machine}
    (hlen : restLen d' σ m' ≤ restLen d σ m)
    (h : budgetKeep d.pc d'.pc (l.S.steps - d.shape.S.steps) = true) :
    CurOk σ m' (budgetAt d'.pc).2 ∧
      budgetOf d' σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  unfold budgetKeep at h
  split at h
  · next hinner =>
    simp only [decide_eq_true_eq] at h
    refine ⟨by rw [hinner]; trivial, ?_⟩
    unfold budgetOf; rw [hinner]; simp only [innerOf]; omega
  · cases h

/-- A call leaf's budget when the return site has no inner budget. -/
theorem call_keep_budget {d d' : CutData} {l : Leaf} {s : Site} {σ : Sig} {x : Idx}
    {m m' m'' : Machine} (C : Ctx d l σ m m') (hSF : s.kind.SiteFine s = true)
    (hsite : SiteA s d'.pc σ x m') (hpost : (calleeOf s.kind).Post σ x m' m'')
    (hR : retLen d l s d' = true) (h' : (budgetAt d'.pc).2 = .none)
    (hK : s.kind.bound + (budgetAt d'.pc).1 + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1) :
    s.kind.bound + budgetOf d' σ m'' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  have hlen := ret_len C hSF hsite hpost hR
  unfold budgetOf
  rw [h']
  simp only [innerOf]
  omega

/-- `144 n` as the code computes it from the count word `w n`. -/
theorem size_eval {env : Env} {n : Nat} (h : (Sym.init 0 0x78 8).eval env = w n)
    (hn : n < 2 ^ 32) :
    (Sym.bin .add (.bin .sll (.init 0 0x78 8) (.lit 7)) (.bin .sll (.init 0 0x78 8) (.lit 4))).eval
      env = w (n * 0x90) := by
  simp only [Sym.eval_bin, Sym.eval_lit, h, BinOp.eval]
  rw [show BitVec.ofNat 64 7 = w 7 from rfl, show BitVec.ofNat 64 4 = w 4 from rfl,
    w_sll (c := 128) (by decide) (by decide) (by omega),
    w_sll (c := 16) (by decide) (by decide) (by omega), w_add_mul]
  congr 1; omega

/-! ## After `toOwnedSlice`'s remap (`DTF+0x2a48`): null -/

/-- The tuple walk (`.awalk 9`, hand-supplied at `DTF+0x1dd8`) from `AuthDone`'s checked tuples. -/
theorem awalk_done {σ : Sig} {m : Machine} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4)
    (hx : HeapA addr% DTF + 0x1dd8 σ m) (fs : List Field) :
    FieldsOk σ m (fs.filter fun f => !(f.v != .awalk 9)) := by
  obtain ⟨L, Xo, Xl, -, hx, -⟩ := hx
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨n, ⟨c, h, p, hl, hs, hnp, -, -, -, -, hok⟩, -⟩ := hx
  exact awalk_fields awalk_sel hl (auth_walk_ok hpre h4 hl hs hnp hok)

theorem remap_ret2 {σ : Sig} {m : Machine} (hA : (mkCut (table[156]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[156]!) σ m Xo ∧ (∃ n, AuthDone σ m Xl n) ∧
      m.reg 10 = 0 := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 156) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 156) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inl (by decide)) hsite hpost hlive hix hb
  rw [show (table[156]!).pc = addr% DTF + 0x2a48 by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hd⟩ := hsx
  have hkd : (siteAt 156).kind = .remap := by decide
  have hSF : (siteAt 156).kind.SiteFine (siteAt 156) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hq : F0.Post mc m := by have := hpost.1; rw [hkd] at this; exact this
  have hSF' : Kind.SiteFine .remap (siteAt 156) = true := by rw [← hkd]; exact hSF
  have hX := blk_call hsite (by decide) hlive hq.2.2 fun a h => .inr h
  exact ⟨L, Xo, Xl, remap_live hSF' hsite hq hpost.2 hlive, hsh, ⟨n, done_lk hk hX hd⟩, hq.2.1⟩

theorem DTF.leaf_2a48_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[156]! (((DTF.plan img).leaves addr% DTF + 0x2a48)[0]!) := by
  intro img
  refine leaf_at_xf (fun f => f.v != .awalk 9) (table[156]!) (table[116]!)
    ((leavesAt addr% DTF + 0x2a48)[0]!) (by decide) (DTF.cut_2a48 img) (by decide) (by decide)
    (noObl (by decide)) (by decide) rfl (by decide) ?_
    (fun σ _ _ _ C hx => awalk_done C.F.common.2.1 (arm4 C.F.arms (by decide)) hx _)
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hsh, ⟨n, hd⟩, -⟩ := remap_ret2 hA
  refine ⟨?_, ?_⟩
  · refine ⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩
    rw [show (table[116]!).pc = addr% DTF + 0x1dd8 by decide]
    simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
    refine ⟨n, done_on (ctx_keptOn C (by decide)) (ctx_blk C hlive) hd, fun hc8 => absurd ?_ hc8⟩
    rw [wordAt_of_load (ctx_word C (o := 0xc8) (s := .lit 0) (by decide) (by decide))]
    rfl
  · exact keep_budget (lenFrom_sound C (rs' := (table[116]!).rest) (by decide)) (by decide)

/-- F0 returned null: the non-null branch is vacuous. -/
theorem DTF.leaf_2a48_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[156]! (((DTF.plan img).leaves addr% DTF + 0x2a48)[1]!) := by
  intro img
  refine leaf_at_xf (fun f => f.v != .awalk 9) (table[156]!) (table[116]!)
    ((leavesAt addr% DTF + 0x2a48)[1]!) (by decide) (DTF.cut_2a48 img) (by decide) (by decide)
    (noObl (by decide)) (by decide) rfl (by decide) (fun σ m m' hA hc C => ?_)
    (fun σ _ _ _ C hx => awalk_done C.F.common.2.1 (arm4 C.F.arms (by decide)) hx _)
  obtain ⟨-, -, -, -, -, -, h10⟩ := remap_ret2 hA
  have hne := hc _ (show SBool.ne (.var 10) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, var_reg (show 10 < 32 by decide), Sym.eval_lit] at hne
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, h10] at hne
  exact absurd hne (by decide)

/-! ## `toOwnedSlice` (`DTF+0x1dd8`): the owned copy of the `n` tuples -/

theorem done_22e4 {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx (table[116]!) l σ m m')
    (hA : (mkCut (table[116]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[116]!) σ m Xo ∧ ∃ n, AuthDone σ m Xl n ∧
      (TX.wordAt m (σ.fr + w 0xc8) ≠ 0 → n = 0 ∧ m.reg 10 = 0) := by
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[116]!).pc = addr% DTF + 0x1dd8 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  exact ⟨L, Xo, Xl, hlive, hsh, hx⟩

/-- No tuples (`DTF+0x1dd8` leaf 0): the empty slice. -/
theorem DTF.leaf_1dd8_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[116]! (((DTF.plan img).leaves addr% DTF + 0x1dd8)[0]!) := by
  intro img
  refine leaf_at_xo (table[116]!) (table[153]!) ((leavesAt addr% DTF + 0x1dd8)[0]!) (by decide)
    (DTF.cut_1dd8 img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hd, -⟩ := done_22e4 C hA
  have hpre := C.F.common.2.1
  have hn32 := done_n hpre (arm4 C.F.arms (by decide)) hd
  have hd' := done_on (ctx_keptOn C (by decide)) (ctx_blk C hlive) hd
  obtain ⟨-, -, -, -, -, -, l78, -⟩ := hd
  have e78 : (Sym.init 0 0x78 8).eval (envOf (table[116]!).shape σ m) = w n := by
    rw [src_init C (by decide) (by decide), wordAt_of_load l78]
  have hz := hc _ (show SBool.eq (.bin .add (.bin .sll (.init 0 120 8) (.lit 7))
    (.bin .sll (.init 0 120 8) (.lit 4))) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, size_eval e78 hn32, Sym.eval_lit, beq_iff_eq] at hz
  have hn0 : n = 0 := by
    have := congrArg BitVec.toNat hz
    rw [show (w (n * 0x90)).toNat = n * 0x90 by simp only [w, BitVec.toNat_ofNat]; omega] at this
    simp at this; omega
  subst hn0
  have r25 : m'.reg 25 = w (0 * 0x90) := by
    rw [show (25 : Fin 32) = Fin.ofNat 32 25 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.bin .sll (.init 0 120 8) (.lit 7)) (.bin .sll (.init 0 120 8) (.lit 4)))
      (by decide)]
    exact size_eval e78 hn32
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    keep_budget (lenFrom_sound C (rs' := (table[153]!).rest) (by decide)) (by decide)⟩
  rw [show (table[153]!).pc = addr% DTF + 0x29c0 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨0, hd', r25, .inl rfl⟩

/-- The owned copy's block (`DTF+0x1dd8` leaf 1; return `DTF+0x275c`): `alloc(0x90 n, 4)`. -/
theorem DTF.leaf_1dd8_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[116]! (((DTF.plan img).leaves addr% DTF + 0x1dd8)[1]!) := by
  intro img
  refine leaf_call_xo (table[116]!) (table[147]!) (siteAt 147) ((leavesAt addr% DTF + 0x1dd8)[1]!)
    allocEntry (by decide) (DTF.cut_1dd8 img) (by decide) (by decide) (noObl (by decide))
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hd, -⟩ := done_22e4 C hA
  have hpre := C.F.common.2.1
  have hn32 := done_n hpre (arm4 C.F.arms (by decide)) hd
  have hd' := done_on (ctx_keptOn C (by decide)) (ctx_blk C hlive) hd
  have hlive' := (heap_leaf C hlive).1
  obtain ⟨-, -, -, -, -, -, l78, -⟩ := hd
  have e78 : (Sym.init 0 0x78 8).eval (envOf (table[116]!).shape σ m) = w n := by
    rw [src_init C (by decide) (by decide), wordAt_of_load l78]
  have hz := hc _ (show SBool.ne (.bin .add (.bin .sll (.init 0 120 8) (.lit 7))
    (.bin .sll (.init 0 120 8) (.lit 4))) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, size_eval e78 hn32, Sym.eval_lit, bne_iff_ne, ne_eq] at hz
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd rfl hz
    · exact h0
  have r11 : m'.reg 11 = w (n * 0x90) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.bin .sll (.init 0 120 8) (.lit 7)) (.bin .sll (.init 0 120 8) (.lit 4)))
      (by decide)]
    exact size_eval e78 hn32
  have r25 : m'.reg 25 = w (n * 0x90) := by
    rw [show (25 : Fin 32) = Fin.ofNat 32 25 from rfl, ctx_regv C (by decide)
      (s := .bin .add (.bin .sll (.init 0 120 8) (.lit 7)) (.bin .sll (.init 0 120 8) (.lit 4)))
      (by decide)]
    exact size_eval e78 hn32
  have r12 : m'.reg 12 = w 4 := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide) (s := .lit 4)
      (by decide)]
    rfl
  have hsz : (m'.reg 11).toNat = n * 0x90 := by
    rw [r11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 (2, .fr 0) (by decide) _ rfl
  have hb : AuthBuf σ m' Xl n 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hb, -⟩ := hd'; exact hb
  obtain ⟨bp, cap, l58, l60, ⟨-, -, hmem⟩, -⟩ := hb
  have hsx : SiteX (table[147]!).pc σ m' Xl := by
    rw [show (table[147]!).pc = addr% DTF + 0x275c by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    exact ⟨n, hd', r11, r25, bp, cap, l58, l60, hmem⟩
  have hidxT : IdxT (table[116]!) σ m (siteAt 147).kind (table[147]!).pc (L, [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive', ?_, hsx, .inl hsh⟩ <;>
      rw [show (siteAt 147).kind = .alloc by decide]
    · exact alloc_pre_dtf CF.common hsp CF.aligned hlive' (by omega) (by omega)
        (by rw [r12]; decide)
    · rfl
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 147) (table[147]!).pc σ (L, [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_keep_budget C (by decide) hsite hpost (by decide) rfl (by decide)

/-- After the owned copy's allocation (`DTF+0x275c`, non-null): the new block of `0x90 n`
bytes beside (and apart from) the buffer. -/
theorem alloc_ret2 {σ : Sig} {m : Machine} (hA : (mkCut (table[147]!)).A σ m)
    (hnz : m.reg 10 ≠ 0) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[147]!) σ m Xo ∧ ∃ n, AuthDone σ m Xl n ∧
      m.reg 25 = w (n * 0x90) ∧
      ∃ bp cap : Word, m.load (σ.fr + w 0x58) 8 = some bp ∧
      m.load (σ.fr + w 0x60) 8 = some cap ∧ (m.reg 10, n * 0x90) ∈ Xl ∧
        (0 < cap.toNat → (bp, cap.toNat * 0x90) ∈ Xl) ∧
        (0 < cap.toNat → Apart (m.reg 10) (n * 0x90) bp (cap.toNat * 0x90)) := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 147) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 147) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inl (by decide)) hsite hpost hlive hix hb
  rw [show (table[147]!).pc = addr% DTF + 0x275c by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, hd, r11, r25, bp, cap, l58, l60, hmem⟩ := hsx
  have hkd : (siteAt 147).kind = .alloc := by decide
  have hSF : (siteAt 147).kind.SiteFine (siteAt 147) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hret := (ret_common hSF hsite hpost).1
  have hq : allocPost σ.A x.1 mc m := by have := hpost.1; rw [hkd] at this; exact this
  rw [hkd] at hix
  have hL : x.1 = L := hix
  rw [hL] at hq
  have hpre := hsite.2.1.2.1
  have h4 : σ.t = 4 := arm4 hsite.2.2.2.1 (by decide)
  have hn := done_n hpre h4 hd
  have hsz : (mc.reg 11).toNat = n * 0x90 := by
    rw [r11]; simp only [w, BitVec.toNat_ofNat]; omega
  have hX := blk_call hsite (by decide) hlive hq.2.1 fun a h => h
  obtain ⟨-, -, hnew⟩ := hq
  rcases hnew with ⟨h0, -⟩ | ⟨-, hheap, hram, -, -, -⟩
  · exact absurd h0 hnz
  rw [hsz] at hheap hram
  have hpos : 0 < n * 0x90 := by
    have := (hsite.2.2.2.2.2.1.1)
    rw [hkd] at this
    have h0 := this.2.1
    rw [hsz] at h0; exact h0
  have hliveM : Live σ m (L ++ [(m.reg 10, n * 0x90)]) (Xo ++ (Xl ++ [(m.reg 10, n * 0x90)])) :=
    live_assoc (live_ext hpre hlive (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact ⟨hpos, hram⟩)
      (List.Perm.refl _) hheap)
  obtain ⟨c, hh, p, hl, hs, hnp, l78, l30, hp, ⟨bp', cap', l58', l60', ⟨hn1, hn2, -⟩, hst⟩, hok⟩ :=
    hd
  rw [l58, Option.some.injEq] at l58'
  rw [l60, Option.some.injEq] at l60'
  subst l58' l60'
  have hst' : Stored σ m bp n :=
    stored_blk hX (k := cap.toNat * 0x90) (fun h => hmem (by omega))
      (Nat.mul_le_mul_right _ (by omega)) hst
  have hmem' : 0 < cap.toNat → (bp, cap.toNat * 0x90) ∈ Xl ++ [(m.reg 10, n * 0x90)] :=
    fun h => List.mem_append_left _ (hmem h)
  refine ⟨_, _, _, hliveM, hsh, n, ⟨c, hh, p, hl, hs, hnp, lk hk (by decide) l78,
    lk hk (by decide) l30, hp, ⟨bp, cap, lk hk (by decide) l58, lk hk (by decide) l60,
    ⟨hn1, hn2, hmem'⟩, hst'⟩, hok⟩, ?_, bp, cap, lk hk (by decide) l58, lk hk (by decide) l60,
    List.mem_append_right _ (List.mem_singleton_self _), hmem',
    fun h => apart_last hliveM (a := (bp, cap.toNat * 0x90)) (hmem h)⟩
  rw [hret.2 25 (by decide)]; exact r25

/-- The owned copy's block (`DTF+0x275c` leaf 0): its address at `S-0x2a8`. -/
theorem DTF.leaf_275c_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[147]! (((DTF.plan img).leaves addr% DTF + 0x275c)[0]!) := by
  intro img
  refine leaf_at_xo (table[147]!) (table[153]!) ((leavesAt addr% DTF + 0x275c)[0]!) (by decide)
    (DTF.cut_275c img) (by decide) (by decide) (noObl (by decide)) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have hne := hc _ (show SBool.ne (.var 10) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, var_reg (show 10 < 32 by decide), Sym.eval_lit, bne_iff_ne,
    ne_eq] at hne
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl] at hne
  obtain ⟨L, Xo, Xl, hlive, hsh, n, hd, r25, bp, cap, l58, l60, hnew, hold, hap⟩ :=
    alloc_ret2 hA hne
  have hk := ctx_keptOn C (os := doneSlots) (by decide)
  have lc8 := ctx_word C (o := 0xc8) (s := .var 10) (by decide) (by decide)
  rw [var_reg (by decide)] at lc8
  have e : ∀ o ∈ doneSlots, ∀ {v : Word}, m.load (σ.fr + w o) 8 = some v →
      m'.load (σ.fr + w o) 8 = some v := fun o ho _ hv => by rw [hk o ho]; exact hv
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    keep_budget (lenFrom_sound C (rs' := (table[153]!).rest) (by decide)) (by decide)⟩
  rw [show (table[153]!).pc = addr% DTF + 0x29c0 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  refine ⟨n, done_on hk (ctx_blk C hlive) hd, ?_, .inr ⟨bp, cap, m.reg 10,
    e _ (by decide) l58, e _ (by decide) l60, lc8, hnew, hold, hap⟩⟩
  rw [show (25 : Fin 32) = Fin.ofNat 32 25 from rfl, ctx_reg C (i' := 25) (by decide) (by decide)
    (by decide)]
  exact r25

/-- The owned copy (`DTF+0x29c0`; return `DTF+0x29d4`): `memcpy(newp, bp, 0x90 n)`. -/
theorem DTF.leaf_29c0_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[153]! (((DTF.plan img).leaves addr% DTF + 0x29c0)[0]!) := by
  intro img
  refine leaf_call_xo (table[153]!) (table[154]!) (siteAt 154) ((leavesAt addr% DTF + 0x29c0)[0]!)
    Layout.memcpyEntry (by decide) (DTF.cut_29c0 img) (by decide) (by decide) (noObl (by decide))
    (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ :=
    src_extra C (by decide) (by decide) hA (show (table[153]!).pc = addr% DTF + 0x29c0 by decide)
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true] at hx
  obtain ⟨n, ho⟩ := hx
  have hpre := C.F.common.2.1
  have hn32 := done_n hpre (arm4 C.F.arms (by decide)) ho.1
  have hlive' := (heap_leaf C hlive).1
  have e25 : m'.reg 25 = m.reg 25 := by
    rw [show (25 : Fin 32) = Fin.ofNat 32 25 from rfl, ctx_reg C (i' := 25) (by decide)
      (by decide) (by decide)]
  have ho' := own_keep (ctx_lowKeep C (by decide)) (ctx_blk C hlive) e25 ho
  have r12 : m'.reg 12 = w (n * 0x90) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, ctx_regv C (by decide) (s := .var 25)
      (by decide), var_reg (by decide)]
    exact ho.2.1
  have hlen : (m'.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hscr : Present m' TX.scratch 8 := CF.common.2.2.2.2.2.2.1
  obtain ⟨hd', -, hor⟩ := ho'
  have hidx : (s154 : Site) → s154 = siteAt 154 →
      (s154.kind.Pre σ ([], [], ⟨[], []⟩) m' ∧ IdxX s154.kind ([], [], ⟨[], []⟩) m' L Xl) ∧
      (n = 0 ∨ m'.load (σ.fr + w 0xc8) 8 = some (m'.reg 10) ∧
        m'.load (σ.fr + w 0x58) 8 = some (m'.reg 11)) := by
    rintro s154 rfl
    rw [show (siteAt 154).kind = .memcpy by decide]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hz : (m'.reg 12).toNat = 0 := by rw [hlen, h0]
      exact ⟨⟨memcpy_pre_gen CF.aligned hscr fun h => absurd hz (by omega), .inl hz⟩, .inl h0⟩
    rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, hnew, hold, -⟩
    · omega
    have r10 : m'.reg 10 = newp := by
      rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_regv C (by decide)
        (s := .init 0 200 8) (by decide), src_init C (by decide) (by decide), ← wordAt_of_load lc8,
        ← ctx_slot C (o := 200) (by decide) (by decide)]
    have r11 : m'.reg 11 = bp := by
      rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, ctx_regv C (by decide)
        (s := .init 0 88 8) (by decide), src_init C (by decide) (by decide), ← wordAt_of_load l58,
        ← ctx_slot C (o := 88) (by decide) (by decide)]
    have hcap := done_cap hd' l60
    obtain ⟨-, hramN, hpresN⟩ := blk_facts hlive' (List.mem_append_right _ hnew)
    obtain ⟨-, hramO, hpresO⟩ := blk_facts hlive' (List.mem_append_right _ (hold (by omega)))
    simp only at hramN hpresN hramO hpresO
    unfold RamRange at hramN hramO
    have hsub : n * 0x90 ≤ cap.toNat * 0x90 := Nat.mul_le_mul_right _ hcap.1
    refine ⟨⟨memcpy_pre_gen CF.aligned hscr fun _ => ?_, .inr ⟨_, hnew,
      fun j hj => ?_⟩⟩, .inr ⟨by rw [r10]; exact lc8, by rw [r11]; exact l58⟩⟩
    · rw [hlen, r10, r11]
      refine ⟨?_, fun j hj => hpresO j (by omega), ⟨hramN.1, hramN.2⟩, hpresN⟩
      simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact .inr ⟨hramO.1, by omega⟩
    · rw [hlen] at hj
      rw [r10]
      unfold Layout.ramHi at hramN
      simp only [InRange]
      rw [toNat_add_ofNat (by omega)]
      omega
  obtain ⟨⟨hpreM, hixM⟩, hc8⟩ := hidx _ rfl
  have hsx : SiteX (table[154]!).pc σ m' Xl := by
    rw [show (table[154]!).pc = addr% DTF + 0x29d4 by decide]
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true]
    exact ⟨n, own_keep (ctx_lowKeep C (by decide)) (ctx_blk C hlive) e25 ho, r12, hc8⟩
  have hidxT : IdxT (table[153]!) σ m (siteAt 154).kind (table[154]!).pc ([], [], ⟨[], []⟩) m' :=
    ⟨hpreM, L, Xo, Xl, hlive', hixM, hsx, .inl hsh⟩
  refine ⟨_, hidxT, fun hidx' m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt 154) (table[154]!).pc σ ([], [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx', hfld, CF.chk⟩
  exact call_keep_budget C (by decide) hsite hpost (by decide) rfl (by decide)

/-- After the owned copy (`DTF+0x29d4`): the `n` tuples copied into the new block, the buffer
DTF's. -/
theorem memcpy_ret2 {σ : Sig} {m : Machine} (hA : (mkCut (table[154]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[154]!) σ m Xo ∧ ∃ n, AuthOwn σ m Xl n ∧
      ∀ newp, m.load (σ.fr + w 0xc8) 8 = some newp → Stored σ m newp n := by
  obtain ⟨mc, x, hsite, hpost⟩ := ret_parts (i := 154) (by decide) (by decide) hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh := srcHeap_at (i := 154) (by decide) (ret_site (by decide) (by decide) hA) (by decide)
    (.inr (by decide)) hsite hpost hlive hix hb
  rw [show (table[154]!).pc = addr% DTF + 0x29d4 by decide] at hsx
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨n, ho, r12, hc8⟩ := hsx
  have hkd : (siteAt 154).kind = .memcpy := by decide
  have hSF : (siteAt 154).kind.SiteFine (siteAt 154) = true := by decide
  have hk := ret_keep hSF hsite hpost fun _ _ => by rw [hkd]; rfl
  have hret := (ret_common hSF hsite hpost).1
  have hq : MemcpyPost mc m := by have := hpost.1; rw [hkd] at this; exact this
  have hpre := hsite.2.1.2.1
  have h4 : σ.t = 4 := arm4 hsite.2.2.2.1 (by decide)
  have hn32 := done_n hpre h4 ho.1
  have hlen : (mc.reg 12).toNat = n * 0x90 := by
    rw [r12]; simp only [w, BitVec.toNat_ofNat]; omega
  obtain ⟨hd, r25, hor⟩ := ho
  have hdst : ∀ a, InRange (mc.reg 10) (mc.reg 12).toNat a → InLive L a := by
    intro a ha
    rcases hc8 with h0 | ⟨hc8, -⟩
    · subst h0; simp only [InRange, hlen] at ha; omega
    rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, hnew, hold, -⟩
    · subst h0; simp only [InRange, hlen] at ha; omega
    rw [lc8, Option.some.injEq] at hc8
    rw [← hc8, hlen] at ha
    exact ⟨_, hlive.2.1.symm.subset (List.mem_append_right _ (List.mem_append_right _ hnew)), ha⟩
  have hlive' := memcpy_liveL hsite.2.1 hq hpost.2 hlive hdst
  obtain ⟨c, hh, p, hl, hs, hn, l78, l30, hp, ⟨bp0, cap0, l580, l600, hbi, hst⟩, hok⟩ := hd
  -- the buffer's tuples survive (apart from the copy), and are copied to the new block
  have hcopy : Stored σ m bp0 n ∧
      ∀ newp, m.load (σ.fr + w 0xc8) 8 = some newp → Stored σ m newp n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact ⟨stored_zero _ _ _, fun _ _ => stored_zero _ _ _⟩
    rcases hc8 with h0 | ⟨hc8, h58⟩
    · omega
    rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, hnew, hold, hap⟩
    · omega
    rw [l58, Option.some.injEq] at l580
    rw [l60, Option.some.injEq] at l600
    subst l580 l600
    rw [lc8, Option.some.injEq] at hc8
    rw [l58, Option.some.injEq] at h58
    have hc0 : 0 < cap.toNat := by have := hbi.1; omega
    have hsub : n * 0x90 ≤ cap.toNat * 0x90 := Nat.mul_le_mul_right _ (by have := hbi.1; omega)
    have hap' := hap hc0
    unfold Apart at hap'
    refine ⟨stored_memcpy hsite.2.1 hq hlive (k := cap.toNat * 0x90)
      (fun _ => List.mem_append_right _ (hold hc0)) hsub
      (fun _ => by rw [← hc8, hlen]; unfold Apart; omega) hst, fun newp' h' => ?_⟩
    rw [lk hk (by decide) lc8, Option.some.injEq] at h'
    subst h'
    exact stored_copy hsite.2.1 hq hlive hc8.symm h58.symm hlen (k := cap.toNat * 0x90)
      (fun _ => List.mem_append_right _ (hold hc0)) hsub (fun _ => List.mem_append_right _ hnew)
      (Nat.le_refl _) (fun _ => by unfold Apart; omega) hst
  refine ⟨L, Xo, Xl, hlive', hsh, n, ⟨⟨c, hh, p, hl, hs, hn, lk hk (by decide) l78,
    lk hk (by decide) l30, hp, ⟨bp0, cap0, lk hk (by decide) l580, lk hk (by decide) l600, hbi,
    hcopy.1⟩, hok⟩, by rw [hret.2 25 (by decide)]; exact r25, ?_⟩, hcopy.2⟩
  rcases hor with h0 | ⟨bp, cap, newp, l58, l60, lc8, hnew, hold, hap⟩
  · exact .inl h0
  · exact .inr ⟨bp, cap, newp, lk hk (by decide) l58, lk hk (by decide) l60, lk hk (by decide) lc8,
      hnew, hold, hap⟩

/-- An empty authorization list (`DTF+0x17c0`, leaf 2): no tuples, the buffer `{16, 0}`. -/
theorem DTF.leaf_17c0_2 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[93]! (((DTF.plan img).leaves addr% DTF + 0x17c0)[2]!) := by
  intro img
  refine leaf_at_xf (fun f => f.v != .awalk 9) (table[93]!) (table[116]!)
    ((leavesAt addr% DTF + 0x17c0)[2]!) (by decide) (DTF.cut_17c0 img) (by decide) (coreChk0 (by decide))
    (fun _ _ hA hc => core_obl (by decide) (DTF.cut_17c0 img) (by decide) (by decide) hA hc)
    (by decide) rfl (by decide) ?_
    (fun σ _ _ _ C hx => awalk_done C.F.common.2.1 (arm4 C.F.arms (by decide)) hx _)
  intro σ m m' hA hc C
  have hpre := C.F.common.2.1
  have herr := hc _ (show SBool.eq (.init 0 688 2) (.lit 0) ∈ _ by decide)
  have hlist := hc _ (show SBool.ne (.bin .and (.init 0 672 1) (.lit 1)) (.lit 0) ∈ _ by decide)
  have hp0 := hc _ (show SBool.eq (.init 0 664 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq] at herr hlist hp0
  obtain ⟨c, h, p, hs, hd, hpw, -⟩ := list_out_at (d := table[93]!) (ko := 656) (k := 9)
    (by decide) (by decide) (by decide) hA (by simpa using herr) (by simpa [isL] using hlist)
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hf := fit_of_arms hpre (arms := [4]) (.inr (by simp [h4])) (by decide) hs
  obtain ⟨-, -, h64⟩ := fits_bounds hf hd
  have hp : p = 0 := by
    rw [hpw] at hp0
    have := congrArg BitVec.toNat hp0
    simp only [w, BitVec.toNat_ofNat, Sym.eval_lit] at this
    omega
  subst hp
  have l30 : m'.load (σ.fr + w 0x30) 8 = some (w 0) := by
    rw [ctx_word C (o := 0x30) (s := .init 0 664 8) (by decide) (by decide)]
    exact congrArg some hpw
  have l78 : m'.load (σ.fr + w 0x78) 8 = some (w 0) :=
    ctx_word C (o := 0x78) (s := .lit 0) (by decide) (by decide)
  obtain ⟨L, Xo, Xl, hlive, hsh⟩ := src_heap C (by decide) (by decide) hA
  have hbuf : AuthBuf σ m' Xl 0 0 :=
    ⟨16, 0, ctx_word C (o := 0x58) (s := .lit 16) (by decide) (by decide),
      ctx_word C (o := 0x60) (s := .lit 0) (by decide) (by decide),
      ⟨by decide, by decide, fun h0 => absurd h0 (by decide)⟩, stored_zero σ m' 16⟩
  have r10 : m'.reg 10 = 0 := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, ctx_regv C (by decide) (s := .lit 0)
      (by decide)]
    rfl
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩,
    keep_budget (lenFrom_sound C (rs' := (table[116]!).rest) (by decide)) (by decide)⟩
  rw [show (table[116]!).pc = addr% DTF + 0x1dd8 by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨0, ⟨c, h, 0, ⟨hs, hd⟩, rfl, Nat.le_refl _, l78, l30, fun h0 => absurd rfl h0, hbuf,
    authsOk_zero _⟩, fun _ => ⟨rfl, r10⟩⟩

end ZesuExec.Fn.DTF
