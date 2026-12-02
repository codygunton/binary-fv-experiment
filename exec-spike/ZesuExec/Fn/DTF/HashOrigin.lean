import ZesuExec.Fn.DTF.AlOrigin

/-!
# DTF: the versioned hashes' buffer row originates at `toOwnedSlice`'s return (programme plan S7,
stage B)

At the F4 return site `DTF+0x1c74` (arm 3) the call leaf to item 11's `decodeItem` tests F4's
error halfword zero and moves F4's result words (pointer, hash count) to the frame word `0xc0`
and `s9`. `f4_hash_ret`: at the return machine F4's new block joins the result blocks and its
result words are the row `.hashes 10`: at the call `HashDone` held, so F4's items were the
list's payloads, which are the flattened hashes `hash_walk_ok` gives. `DTF.leaf_1c74_1` is
the call leaf with that row proved (`leaf_call_xb`); the call site's other rows are carried.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## The hash items: 32 bytes each -/

/-- The items after the first 32-byte string are 32-byte strings. -/
theorem hashesOk_rest {b : List Byte} {n h : Nat} (hok : HashesOk b (n + 1))
    (hd : F2.decode b = .success false h 32) : HashesOk (TX.itemRest b h 32) n := fun i hi c hc => by
  have hs : skip (i + 1) b = some (TX.itemConsumed h 32 + c) := by
    simp only [skip, hd]; rw [← TX.itemRest, hc]; rfl
  have := hok (i + 1) (by omega) _ hs
  rwa [TX.itemRest, List.drop_drop]

/-- `n` 32-byte strings take at least `32 n` bytes. -/
theorem hashes_skip_ge : ∀ {n : Nat} {b : List Byte} {c : Nat}, HashesOk b n →
    skip n b = some c → n * 32 ≤ c
  | 0, _, _, _, _ => by simp
  | n + 1, b, c, hok, hs => by
    obtain ⟨h, hd⟩ := hok 0 (by omega) 0 rfl
    simp only [List.drop_zero] at hd
    have hh9 := (decode_hdr hd).1
    simp only [skip, hd] at hs
    obtain ⟨c', h', rfl⟩ := Option.map_eq_some_iff.mp hs
    have := hashes_skip_ge (hashesOk_rest hok hd) (by rwa [TX.itemRest])
    simp only [TX.itemConsumed]
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [Nat.succ_mul]
    omega

/-- A frame halfword that loads as 2 is not 0. -/
theorem init_two {sh : Shape} {σ : Sig} {m : Machine} {o : Nat}
    (h : m.load (σ.fr + w o) 2 = some 2) : (Sym.init 0 o 2).eval (envOf sh σ m) ≠ 0 := by
  have hb : BytesAt m (σ.fr + w o) ((List.range 2).map (byteOf 2)) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [load_bytes h (by decide) i hi]
    simp
  rw [show Sym.init 0 o 2 = Sym.init 0 (o + 0) 2 from rfl,
    init_frame hb (off := 0) (n := 2) (by simp)]
  decide

/-! ## F4's return -/

/-- A cut with a call site has it as `siteAt`. -/
theorem site_some {i : Nat} (h : (table[i]!).site.isSome = true) :
    (table[i]!).site = some (siteAt i) := by
  unfold siteAt
  cases hc : (table[i]!).site with
  | none => rw [hc] at h; cases h
  | some s => rfl

/-- At the F4 return site `DTF+0x1c74` whose leaf tests F4's error halfword zero: a live list whose
result blocks `Xo` carry the source's rows and, with F4's new block `R`, the row `.hashes 10` at
F4's result words (frame offsets `0x270`, `0x278`). -/
theorem f4_hash_ret {σ : Sig} {m : Machine} (hA : (mkCut (table[111]!)).A σ m)
    (hz : (Sym.init 0 640 2).eval (envOf (table[111]!).shape σ m) = 0) :
    ∃ L Xo Xl R, Live σ m L (Xo ++ (Xl ++ R)) ∧ SrcBufsOk (table[111]!) σ m Xo ∧
      BufVal.At σ m (Xo ++ R) (TX.wordAt m (σ.fr + w 624)) (TX.wordAt m (σ.fr + w 632))
        (.hashes 10) := by
  have hpc : (table[111]!).pc ≠ entry := by decide
  have hs : (table[111]!).site = some (siteAt 111) := site_some (by decide)
  have hkind : (siteAt 111).kind = .f4 := by decide
  have hSF : (siteAt 111).kind.SiteFine (siteAt 111) = true := by decide
  simp only [mkCut, if_neg hpc, ACut, hs, show (table[111]!).plain = false by decide,
    Bool.false_eq_true, false_and, false_or, Option.some.injEq, exists_eq_left'] at hA
  obtain ⟨mc, x, hsite, hpost⟩ := hA
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  obtain ⟨-, Xo', -, -, hsb, hX⟩ := srcBufs_ret hs (by decide) hSF hsite hpost hlive hix hb
  rw [hX (.inl (by rw [hkind]; decide))] at hsb
  have hcm := hsite.2.1
  have hpre := hcm.2.1
  have h3 : σ.t = 3 := arm3 hsite.2.2.2.1 (by decide)
  rw [show (table[111]!).pc = addr% DTF + 0x1c74 by decide] at hsx
  simp only [SiteX, Nat.reduceEqDiff, if_false, if_true] at hsx
  obtain ⟨c, h, p, N, hl, hsN, hok, hdr⟩ := hsx
  -- F4's items are the header's bytes: the list's payloads
  have hpre4 := hsite.2.2.2.2.2.1.1
  replace hpre4 : ToOwned.PreAt img F4.elemBytes σ.A x.1 x.2.1 mc := by rw [hkind] at hpre4; exact hpre4
  have hil := hpre4.2.2.2.2.2.2.2.2.2.2.1
  have hib := hpre4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hkind] at hix
  obtain ⟨hL0, hbuf⟩ : x.1 = L ∧ BufOwn Xl (ToOwned.listPtr mc) (ToOwned.listCap mc) := hix
  have hres : mc.reg 10 = σ.fr + w 0x270 := hsite.2.2.1.1 (10, .fr 0x270) (by decide) _ rfl
  have hhdr : mc.reg 11 = σ.fr + w 0x258 := hsite.2.2.1.1 (11, .fr 0x258) (by decide) _ rfl
  obtain ⟨p0, cap, l0, l8, l16, hnr, hp0, hbo, hlen, hbs⟩ := hdr
  have ep : ToOwned.listPtr mc = p0 := by simp [ToOwned.listPtr, ToOwned.wordAt, hhdr, l0]
  have en : ToOwned.listLen mc = w N := by
    simp only [ToOwned.listLen, ToOwned.wordAt, hhdr]; rw [fr_add8, l8]; rfl
  have ec : ToOwned.listCap mc = cap := by
    simp only [ToOwned.listCap, ToOwned.wordAt, hhdr]; rw [fr_add16, l16]; rfl
  have hle := hashList_le hpre h3 hl
  have hNp := hashes_skip_ge hok hsN
  have hlen32 := len_lt32 hpre
  have hN64 : (w N).toNat = N := by simp only [w, BitVec.toNat_ofNat]; omega
  rw [en, hN64] at hil
  rw [ep] at hib
  have hxe : x.2.1 = itemsBytes N (TX.itemPayload (σ.payload.drop c) h p) :=
    bytes_unique hib hbs (by rw [hil, hlen]; rfl)
  obtain ⟨hs0, hw0, hsl, hsf⟩ := hash_walk_ok hpre h3 hl hsN (by omega) hok
  -- the row from F4's result words
  have hrow : ∀ (R : List (Word × Nat)) (q : Word), m.load (σ.fr + w 624) 8 = some q →
      m.load (σ.fr + w 632) 8 = some (w N) →
      (N ≠ 0 → InBlocks (Xo ++ R) q (N * 32) ∧ BytesAt m q (itemsBytes N
        (TX.itemPayload (σ.payload.drop c) h p))) →
      BufVal.At σ m (Xo ++ R) (TX.wordAt m (σ.fr + w 624)) (TX.wordAt m (σ.fr + w 632))
        (.hashes 10) := by
    intro R q hq hn hB c' hs' h' p' hd' hs1 hw1
    obtain ⟨hs10, hd⟩ := hl
    rw [hs10, Option.some.injEq] at hs'
    subst hs'
    rw [hd] at hd'
    cases hd'
    rw [hw0, Option.some.injEq] at hw1
    subst hw1
    rw [wordAt_of_load hn, wordAt_of_load hq, hsl]
    refine ⟨rfl, fun hne => ?_⟩
    have hN0 : N ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero (by rw [hsl, h0]))
    obtain ⟨hin, hby⟩ := hB hN0
    rw [hsf]
    exact ⟨by rw [itemsBytes_len (hashesOk_le hok (Nat.le_refl _))]; exact hin, hby⟩
  obtain ⟨hq, -⟩ := hpost
  replace hq : ToOwned.PostAt img F4.elemBytes σ.A x.1 x.2.1 F4.emptyPtr mc m := by rw [hkind] at hq; exact hq
  rw [hL0] at hq
  obtain ⟨-, -, hbr⟩ := hq
  rw [en, hN64] at hbr
  have hres8 : mc.reg 10 + 8 = σ.fr + w 632 := by rw [hres, fr_add8]
  have hres16 : mc.reg 10 + 16 = σ.fr + w 640 := by rw [hres, fr_add16]
  split at hbr
  · -- no hashes: the buffer (if any) freed, the slice `{p, 0}`
    next hN0 =>
    subst hN0
    obtain ⟨-, ⟨r0, r8, -, -⟩, hheap, -⟩ := hbr
    rw [hres] at r0
    rw [hres8] at r8
    have hrow' := hrow [] _ r0 r8 (fun h0 => absurd rfl h0)
    rw [ep, ec] at hbuf hheap
    split at hheap
    · next h0 =>
      exact ⟨_, Xo, _, [], by rw [List.append_nil]; exact live_dropL hlive (hbuf h0) hheap, hsb,
        hrow'⟩
    · exact ⟨L, Xo, Xl, [], by rw [List.append_nil]; exact ⟨hheap, hlive.2.1, hlive.2.2⟩, hsb,
        hrow'⟩
  · next hN0 =>
    rcases hbr with ⟨p', -, hR', hbp, -, ⟨r0, r8, -, -⟩, hheap', -⟩ | ⟨-, ⟨-, he, -⟩, -, -⟩
    · rw [hres] at r0
      rw [hres8] at r8
      rw [hxe] at hbp
      rw [ep, ec] at hbuf hheap'
      have h0 : 0 < cap.toNat := by omega
      have hpos : 0 < N * F4.elemBytes := by unfold F4.elemBytes; omega
      have hlive' := live_swapL hpre hlive (hbuf h0) (nb := (p', N * F4.elemBytes)) hpos hR' hheap'
      refine ⟨_, Xo, _, [(p', N * F4.elemBytes)], hlive', hsb, hrow _ _ r0 r8 fun _ => ⟨?_, hbp⟩⟩
      exact inBlocks_self (List.mem_append_right _ (List.mem_singleton_self _)) hR'
        (by unfold F4.elemBytes; omega)
    · rw [hres16] at he
      exact absurd hz (init_two he)

/-! ## The call leaf -/

def isHashes (b : BufRow) : Bool :=
  match b.v with
  | .hashes _ => true
  | _ => false

/-- Every hashes row of the call site `r` is item 10's at locations the leaf sets to F4's result
words (frame offsets `0x270`, `0x278`). -/
def hashOrg (l : Leaf) (r : Nat) : Bool :=
  (siteBufs r).all fun b => !isHashes b || (b.loc.fine && b.len.fine && b.v == .hashes 10 &&
    b.loc.sym l.S == .init 0 624 8 && b.len.sym l.S == .init 0 632 8)

/-- F4 returned without error (`DTF+0x1c74`, leaf 1): the hashes' row originates here
(`f4_hash_ret`), the call site's other rows are carried; item 11's `decodeItem`. -/
theorem DTF.leaf_1c74_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[111]! (((DTF.plan img).leaves addr% DTF + 0x1c74)[1]!) := by
  intro img
  show LeafGoal (vcPlan img) (mkCut (table[111]!)) ((leavesAt addr% DTF + 0x1c74)[1]!)
  have hpc : (table[111]!).pc ≠ entry := by decide
  have hsrc : SrcOk (table[111]!) = true := by decide
  have hs' : (table[112]!).site = some (siteAt 112) := site_some (by decide)
  have hsrc' : SrcOk (table[112]!) = true := by decide
  have horg : hashOrg ((leavesAt addr% DTF + 0x1c74)[1]!) (table[112]!).pc = true := by decide
  refine leaf_call_xb (fun b => !isHashes b) (table[111]!) (table[112]!) (siteAt 112)
    ((leavesAt addr% DTF + 0x1c74)[1]!) F2.entry hpc (DTF.cut_1c74 img) hsrc (by decide) (by decide) rfl hs'
    (by decide) fun σ m m' hA hc C CF hcar => ?_
  have hz := hc _ (show SBool.eq (.init 0 640 2) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at hz
  obtain ⟨L, Xo, Xl, R, hlive, hsb, hal⟩ := f4_hash_ret hA hz
  have hsh : SrcHeap (table[111]!) σ m Xo := ⟨⟨L, Xl ++ R, hlive⟩, hsb⟩
  have hbo := hcar Xo hsh
  have hperm : (Xo ++ (Xl ++ R)).Perm ((Xo ++ R) ++ Xl) := by
    rw [List.append_assoc]; exact (List.perm_append_comm).append_left Xo
  obtain ⟨hlive2, hkeep⟩ := heap_leaf C (live_perm hlive hperm)
  have hxk : XoKept (Xo ++ R) m m' := fun b hb a ha =>
    hkeep b (List.mem_append_left _ hb) a ha
  have hSF : (siteAt 112).kind.SiteFine (siteAt 112) = true := by
    simp only [SrcOk, hs', RetCheck, Bool.and_eq_true] at hsrc'; exact hsrc'.1.1.1
  obtain ⟨x0, -, -, -, -, -, hpre0, -⟩ := call_idx C hpc hsrc hA hc CF.common CF.shape CF.arms
    CF.rest CF.chk hSF (by decide) CF.aligned (heap_leaf C hlive).1 hsh
  have hidx : IdxOk (siteAt 112).kind (table[112]!).pc σ x0 m' := by
    refine ⟨hpre0, L, Xo ++ R, Xl, hlive2, by rw [show (siteAt 112).kind = .f2 by decide]; trivial,
      siteX_of_no (by decide) σ m' Xl, fun b hb hg => ?_⟩
    cases hab : isHashes b with
    | false =>
      exact bufAt_mono (fun c hc => List.mem_append_left _ hc)
        (hbo b (List.mem_filter.mpr ⟨hb, by simp [hab]⟩) hg)
    | true =>
      have h1 := List.all_eq_true.mp horg b hb
      simp only [hab, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨⟨hf1, hf2⟩, hv⟩, hl1⟩, hl2⟩ := h1
      rw [loc_word_eval C.wf' C.hm' C.hS' hf1, loc_word_eval C.wf' C.hm' C.hS' hf2, hl1, hl2,
        src_init C (by decide) (by decide), src_init C (by decide) (by decide), hv]
      exact bufAt_keep hxk rfl hal
  refine ⟨x0, hidx, fun m'' hpost => ?_⟩
  have hsite : SiteA (siteAt 112) (table[112]!).pc σ x0 m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, CF.fields, CF.chk⟩
  have hbud : budgetCall (table[111]!).pc (table[112]!).pc (siteAt 112).kind.bound
      (((leavesAt addr% DTF + 0x1c74)[1]!).S.steps - (table[111]!).shape.S.steps) = true := by decide
  unfold budgetCall at hbud
  split at hbud
  · next hinner =>
    simp only [decide_eq_true_eq] at hbud
    exact call_keep_budget C hSF hsite hpost (by decide) hinner hbud
  · cases hbud

end ZesuExec.Fn.DTF
