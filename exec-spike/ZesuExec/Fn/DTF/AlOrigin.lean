import ZesuExec.Fn.DTF.AuthOwn

/-!
# DTF: the access list's buffer row originates at TX's return (programme plan S7, stage B)

At each of the four TX return sites (`DTF+0x1564`, `DTF+0x178c`, `DTF+0x1848`, `DTF+0x19b8`) the
call leaf to the next item's `decodeItem` tests TX's error halfword zero and copies TX's result
words (entries pointer, entry count) to the frame words `0x98`/`0x90`. `tx_al_ret`: at the return
machine TX's returned blocks join the result blocks (`Xo ++ R`) and its result words are the row
`.al k` of the accepted access list item `k`. `leaf_tx_al` is the call leaf with that row proved
(`leaf_call_xb`); the call site's other rows are carried.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## The walk's entries: addresses of at most 20 bytes, keys of at most 32 -/

theorem keysWalk_len : ∀ (fuel : Nat) (b : List Byte) (ks : List (List Byte)),
    (TX.keysWalk fuel b).2 = some ks → ∀ y ∈ ks, y.length ≤ TX.keySize
  | _, [], ks, h => by simp only [TX.keysWalk, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, ks, h => by simp [TX.keysWalk] at h
  | fuel + 1, x :: xs, ks, h => by
    simp only [TX.keysWalk] at h
    split at h
    · next kh kp hd =>
      split at h
      · next h32 =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks', hks', rfl⟩ := h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [TX.itemPayload, List.length_take, h32, TX.keySize]; omega
        · exact keysWalk_len fuel _ ks' hks' y hy
      · cases h
    · cases h

theorem entryWalk_val {e : List Byte} {v : TX.EntryValue} (h : (TX.entryWalk e).2 = some v) :
    v.address.length ≤ 20 ∧ ∀ y ∈ v.keys, y.length ≤ TX.keySize := by
  unfold TX.entryWalk at h
  split at h
  · next ah al hd =>
    split at h
    · next h20 =>
      dsimp only at h
      split at h
      · next kh kl hk =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks, hks, rfl⟩ := h
        exact ⟨by simp only [TX.itemPayload, List.length_take, h20]; omega,
          keysWalk_len _ _ ks hks⟩
      · cases h
    · cases h
  · cases h

theorem entriesWalk_val : ∀ (fuel : Nat) (b : List Byte) (vs : List TX.EntryValue),
    (TX.entriesWalk fuel b).2 = some vs →
      ∀ e ∈ vs, e.address.length ≤ 20 ∧ ∀ y ∈ e.keys, y.length ≤ TX.keySize
  | _, [], vs, h => by simp only [TX.entriesWalk, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, vs, h => by simp [TX.entriesWalk] at h
  | fuel + 1, x :: xs, vs, h => by
    simp only [TX.entriesWalk] at h
    split at h
    · next eh el hd =>
      split at h
      · next v hv =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨vs', hvs', rfl⟩ := h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact entryWalk_val hv
        · exact entriesWalk_val fuel _ vs' hvs' e he
      · cases h
    · cases h

theorem candidate_val {b : List Byte} {es : List TX.EntryValue} {n : Nat}
    (h : TX.candidate b = .accepted es n) :
    ∀ e ∈ es, e.address.length ≤ 20 ∧ ∀ y ∈ e.keys, y.length ≤ TX.keySize := by
  simp only [TX.candidate, TX.walk] at h
  split at h
  · next hh p hd =>
    split at h
    · next vs hvs =>
      simp only [TX.Candidate.accepted.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact entriesWalk_val _ _ _ hvs
    · cases h
  · cases h

theorem entriesBytes_len_le : ∀ (es : List TX.EntryValue) (is : List TX.EntryImage),
    (∀ x ∈ List.zip es is, x.2.padding.length = 4) → (∀ e ∈ es, e.address.length ≤ 20) →
    (TX.entriesBytes es is).length ≤ TX.entrySize * es.length
  | [], _, _, _ => by simp [TX.entriesBytes]
  | _ :: _, [], _, _ => by simp [TX.entriesBytes]
  | e :: es, i :: is, hp, ha => by
    have ih := entriesBytes_len_le es is (fun x hx => hp x (by simp [hx]))
      fun e he => ha e (by simp [he])
    have h1 := hp (e, i) (by simp)
    have h2 := ha e (by simp)
    simp only [TX.entriesBytes, List.zipWith_cons_cons, List.flatten_cons,
      List.length_append] at ih ⊢
    simp only [TX.entryBytes, TX.wordBytes, List.length_append, List.length_map,
      List.length_range, h1, TX.entrySize, List.length_cons] at ih ⊢
    omega

theorem flatten_len_le (ks : List (List Byte)) (h : ∀ y ∈ ks, y.length ≤ TX.keySize) :
    ks.flatten.length ≤ TX.keySize * ks.length := by
  induction ks with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have := h y (by simp)
    have := ih fun z hz => h z (by simp [hz])
    rw [Nat.mul_succ]; omega

/-! ## TX's returned blocks -/

theorem mem_returned_entries {p : Word} {es : List TX.EntryValue} {is : List TX.EntryImage}
    (hne : es ≠ []) : (p, TX.entrySize * es.length) ∈ TX.returnedBlocks p es is := by
  simp [TX.returnedBlocks, hne]

theorem mem_returned_keys {p : Word} {es : List TX.EntryValue} {is : List TX.EntryImage}
    {y : TX.EntryValue × TX.EntryImage} (hy : y ∈ List.zip es is) (hk : y.1.keys ≠ []) :
    (y.2.keysPtr, TX.keySize * y.1.keys.length) ∈ TX.returnedBlocks p es is := by
  simp only [TX.returnedBlocks, List.mem_append, List.mem_filterMap]
  exact .inr ⟨y, hy, by simp [hk]⟩

/-- Bytes of a RAM range inside the block it is. -/
theorem inBlocks_self {X : List (Word × Nat)} {p : Word} {n : Nat} (hb : (p, n) ∈ X)
    (hram : RamRange p n) {k : Nat} (hk : k ≤ n) : InBlocks X p k := by
  refine ⟨(p, n), hb, fun j hj => ?_⟩
  unfold RamRange Layout.ramHi at hram
  simp only [InRange]
  rw [toNat_add_ofNat (by omega)]
  omega

/-- At a TX return site whose leaf tests TX's error halfword zero: a live list whose result blocks
`Xo` carry the source's rows and, with TX's returned blocks `R`, the access list row of item `k`
(the call's `rest` slice) at TX's result words. -/
theorem tx_al_ret {d : CutData} {s : Site} {σ : Sig} {m : Machine} {ko ro k : Nat}
    (hpc : d.pc ≠ entry) (hsrc : SrcOk d = true) (hs : d.site = some s) (hpl : d.plain = false)
    (hts : txSite s = some (ko, ro)) (hr0 : (⟨.slot ro, false, k⟩ : RestLoc) ∈ s.rest)
    (hr1 : (⟨.slot (ro + 8), true, k⟩ : RestLoc) ∈ s.rest) (hA : (mkCut d).A σ m)
    (hz : (Sym.init 0 (ko + 16) 2).eval (envOf d.shape σ m) = 0) :
    ∃ L Xo Xl R, Live σ m L (Xo ++ (Xl ++ R)) ∧ SrcBufsOk d σ m Xo ∧
      BufVal.At σ m (Xo ++ R) (TX.wordAt m (σ.fr + w ko)) (TX.wordAt m (σ.fr + w (ko + 8)))
        (.al k) := by
  obtain ⟨hkind, hko, hro⟩ := txSite_spec hts
  have hSF : s.kind.SiteFine s = true := by
    simp only [SrcOk, hs, RetCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1
  simp only [mkCut, if_neg hpc, ACut, hs, hpl, Bool.false_eq_true, false_and, false_or,
    Option.some.injEq, exists_eq_left'] at hA
  obtain ⟨mc, x, hsite, hpost⟩ := hA
  obtain ⟨L, Xo, Xl, hlive, hix, -, hb⟩ := hsite.2.2.2.2.2.1.2
  obtain ⟨-, Xo', -, -, hsb, hX⟩ := srcBufs_ret hs hpl hSF hsite hpost hlive hix hb
  rw [hX (.inl (by rw [hkind]; decide))] at hsb
  have hcm := hsite.2.1
  have hav := hcm.avail
  have hpre := hcm.2.1
  have hlen := payload_len hpre
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hres : mc.reg 10 = σ.fr + w ko := hsite.2.2.1.1 _ (lookup_mem (regFr_spec hko)) _ rfl
  have hrst : mc.reg 12 = σ.fr + w ro := hsite.2.2.1.1 _ (lookup_mem (regFr_spec hro)) _ rfl
  obtain ⟨c0, hs0, hw0⟩ := hsite.2.2.2.2.1 _ hr0
  obtain ⟨c1, hs1, hw1⟩ := hsite.2.2.2.2.1 _ hr1
  rw [hs0, Option.some.injEq] at hs1
  subst hs1
  simp only [Loc.word, Bool.false_eq_true, if_false, if_true] at hw0 hw1
  have hcl : c0 ≤ σ.len := by have := skip_le hs0; omega
  have hr8 : mc.reg 12 + 8 = σ.fr + w (ro + 8) := by
    rw [hrst, show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]
    rw [add_add_ofNat]
  have hres8 : mc.reg 10 + 8 = σ.fr + w (ko + 8) := by
    rw [hres, show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]
    rw [add_add_ofNat]
  -- TX's input is the payload after `c0`
  have hidx := hsite.2.2.2.2.2.1
  rw [hkind] at hidx
  obtain ⟨hpreT, -⟩ := hidx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hib, hil, -⟩ := hpreT
  rw [hrst] at hib
  rw [hr8] at hil
  rw [hw0] at hib
  rw [hw1] at hil
  have hil' : x.2.2.input.length = σ.len - c0 := by
    rw [hil]; simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hin : x.2.2.input = σ.payload.drop c0 :=
    bytes_unique hib (input_bytes hav hcl) (by rw [hil', List.length_drop, hlen])
  rw [hkind] at hix
  obtain ⟨hgL, hL0⟩ : x.2.2.L = x.1 ∧ x.1 = L := hix
  obtain ⟨hq, -⟩ := hpost
  replace hq : TX.PostAt img σ.A x.2.2 mc m := by rw [hkind] at hq; exact hq
  obtain ⟨-, -, -, cls, consumed, hallow, -, -, himg⟩ := hq
  simp only at himg
  cases cls with
  | invalidInput | allocationFailure =>
    exfalso
    obtain ⟨-, -, h3, -⟩ := himg
    rw [hres, show σ.fr + w ko + 16 = σ.fr + w (ko + 16) by
      rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl]; simp only [w]
      rw [add_add_ofNat]] at h3
    rw [init_three h3] at hz
    exact absurd hz (by decide)
  | ok es =>
  have hcand : TX.candidate (σ.payload.drop c0) = .accepted es consumed := by
    rw [← hin]; exact hallow
  obtain ⟨p, is, hl0, hl8, -, hlis, hne, hbytes, hz', L', hperm, hheap⟩ := himg
  rw [hgL, hL0] at hperm
  have hlive' := live_assoc (live_ext hpre hlive (returned_ok hne fun y hy => (hz' y hy).2.1)
    hperm hheap)
  have hval := candidate_val hcand
  refine ⟨L', Xo, Xl, TX.returnedBlocks p es is, hlive', hsb, ?_⟩
  intro c hs' es' n' hc'
  rw [hs0, Option.some.injEq] at hs'
  subst hs'
  rw [hcand, TX.Candidate.accepted.injEq] at hc'
  obtain ⟨rfl, -⟩ := hc'
  have hR : ∀ b ∈ TX.returnedBlocks p es is, b ∈ Xo ++ TX.returnedBlocks p es is :=
    fun b hb => List.mem_append_right _ hb
  refine ⟨?_, is, hlis, fun hne' => ⟨?_, ?_⟩, fun y hy => ⟨(hz' y hy).1, fun hk => ?_⟩⟩
  · rw [← hres8, wordAt_of_load hl8]
  · rw [← hres, wordAt_of_load hl0]
    exact inBlocks_self (hR _ (mem_returned_entries hne')) (hne hne')
      (entriesBytes_len_le es is (fun y hy => (hz' y hy).1) fun e he => (hval e he).1)
  · rw [← hres, wordAt_of_load hl0]; exact hbytes
  · have hy1 := List.of_mem_zip hy
    have hram := (hz' y hy).2.1 hk
    have hblk := hR _ (mem_returned_keys (p := p) hy hk)
    exact ⟨inBlocks_self hblk hram (Nat.le_refl _),
      inBlocks_self hblk hram (flatten_len_le _ (hval y.1 hy1.1).2), (hz' y hy).2.2⟩

/-! ## The call leaf of a TX return site -/

def isAl (b : BufRow) : Bool :=
  match b.v with
  | .al _ => true
  | _ => false

/-- Every access list row of the call site `r` is item `k`'s at locations the leaf sets to TX's
result words (frame offsets `ko`, `ko + 8`). -/
def alOrg (l : Leaf) (r ko k : Nat) : Bool :=
  (siteBufs r).all fun b => !isAl b || (b.loc.fine && b.len.fine && b.v == .al k &&
    b.loc.sym l.S == .init 0 ko 8 && b.len.sym l.S == .init 0 (ko + 8) 8)

/-- The call leaf of a TX return site testing TX's error halfword zero: the call site's access
list rows originate here (`tx_al_ret`), its other rows are carried. -/
theorem leaf_tx_al (d d' : CutData) (s s' : Site) (l : Leaf) (t ko ro k : Nat)
    (hpc : d.pc ≠ entry) (hcut : CutOK (vcPlan img) (mkCut d)) (hsrc : SrcOk d = true)
    (hck : CoreChk d l = true) (hs : d.site = some s) (hpl : d.plain = false)
    (hts : txSite s = some (ko, ro)) (hr0 : (⟨.slot ro, false, k⟩ : RestLoc) ∈ s.rest)
    (hr1 : (⟨.slot (ro + 8), true, k⟩ : RestLoc) ∈ s.rest)
    (hi0 : (Loc.slot ko).sym d.shape.S = .init 0 ko 8)
    (hi8 : (Loc.slot (ko + 8)).sym d.shape.S = .init 0 (ko + 8) 8)
    (hko : ko + 16 ≤ frameBytes)
    (hcond : SBool.eq (.init 0 (ko + 16) 2) (.lit 0) ∈ l.conds)
    (hex : l.exit = .call t d'.pc) (ht : targetOf d'.pc = some d') (hs' : d'.site = some s')
    (hkd : s'.kind = .f2) (hsrc' : SrcOk d' = true)
    (hcl : CallChkB (fun b => !isAl b) d l d' s' t d'.pc = true) (hargs : argsOk d l s' = true)
    (hnsx : noSiteX d'.pc = true) (hlr : retLen d l s' d' = true)
    (hbud : budgetCall d.pc d'.pc s'.kind.bound (l.S.steps - d.shape.S.steps) = true)
    (horg : alOrg l d'.pc ko k = true) : LeafGoal (vcPlan img) (mkCut d) l := by
  refine leaf_call_xb (fun b => !isAl b) d d' s' l t hpc hcut hsrc hck hex ht hs' hcl
    fun σ m m' hA hc C CF hcar => ?_
  have hz := hc _ hcond
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at hz
  obtain ⟨L, Xo, Xl, R, hlive, hsb, hal⟩ := tx_al_ret hpc hsrc hs hpl hts hr0 hr1 hA hz
  have hsh : SrcHeap d σ m Xo := ⟨⟨L, Xl ++ R, hlive⟩, hsb⟩
  have hbo := hcar Xo hsh
  have hperm : (Xo ++ (Xl ++ R)).Perm ((Xo ++ R) ++ Xl) := by
    rw [List.append_assoc]; exact (List.perm_append_comm).append_left Xo
  obtain ⟨hlive2, hkeep⟩ := heap_leaf C (live_perm hlive hperm)
  have hxk : XoKept (Xo ++ R) m m' := fun b hb a ha =>
    hkeep b (List.mem_append_left _ hb) a ha
  have hSF : s'.kind.SiteFine s' = true := by
    simp only [SrcOk, hs', RetCheck, Bool.and_eq_true] at hsrc'; exact hsrc'.1.1.1
  obtain ⟨x0, -, -, -, -, -, hpre0, -⟩ := call_idx C hpc hsrc hA hc CF.common CF.shape CF.arms
    CF.rest CF.chk hSF hargs CF.aligned (heap_leaf C hlive).1 hsh
  have hidx : IdxOk s'.kind d'.pc σ x0 m' := by
    refine ⟨hpre0, L, Xo ++ R, Xl, hlive2, by rw [hkd]; trivial, siteX_of_no hnsx σ m' Xl,
      fun b hb hg => ?_⟩
    cases hab : isAl b with
    | false =>
      exact bufAt_mono (fun c hc => List.mem_append_left _ hc)
        (hbo b (List.mem_filter.mpr ⟨hb, by simp [hab]⟩) hg)
    | true =>
      have h1 := List.all_eq_true.mp horg b hb
      simp only [hab, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨⟨hf1, hf2⟩, hv⟩, hl1⟩, hl2⟩ := h1
      rw [loc_word_eval C.wf' C.hm' C.hS' hf1, loc_word_eval C.wf' C.hm' C.hS' hf2, hl1, hl2,
        src_init C (by omega) hi0, src_init C (by omega) hi8, hv]
      exact bufAt_keep hxk rfl hal
  refine ⟨x0, hidx, fun m'' hpost => ?_⟩
  have hsite : SiteA s' d'.pc σ x0 m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, CF.fields, CF.chk⟩
  unfold budgetCall at hbud
  split at hbud
  · next hinner =>
    simp only [decide_eq_true_eq] at hbud
    exact call_keep_budget C hSF hsite hpost hlr hinner hbud
  · cases hbud

theorem DTF.leaf_1564_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[84]! (((DTF.plan img).leaves addr% DTF + 0x1564)[1]!) :=
  fun img => leaf_tx_al (table[84]!) (table[85]!) (siteAt 84) (siteAt 85) ((leavesAt addr% DTF + 0x1564)[1]!)
    F2.entry 400 336 7 (by decide) (DTF.cut_1564 img) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem DTF.leaf_178c_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[92]! (((DTF.plan img).leaves addr% DTF + 0x178c)[1]!) :=
  fun img => leaf_tx_al (table[92]!) (table[93]!) (siteAt 92) (siteAt 93) ((leavesAt addr% DTF + 0x178c)[1]!)
    F2.entry 544 336 8 (by decide) (DTF.cut_178c img) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem DTF.leaf_1848_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[95]! (((DTF.plan img).leaves addr% DTF + 0x1848)[1]!) :=
  fun img => leaf_tx_al (table[95]!) (table[96]!) (siteAt 95) (siteAt 96) ((leavesAt addr% DTF + 0x1848)[1]!)
    F2.entry 448 336 8 (by decide) (DTF.cut_1848 img) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem DTF.leaf_19b8_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[101]! (((DTF.plan img).leaves addr% DTF + 0x19b8)[1]!) :=
  fun img => leaf_tx_al (table[101]!) (table[102]!) (siteAt 101) (siteAt 102) ((leavesAt addr% DTF + 0x19b8)[1]!)
    F2.entry 496 336 8 (by decide) (DTF.cut_19b8 img) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ZesuExec.Fn.DTF
