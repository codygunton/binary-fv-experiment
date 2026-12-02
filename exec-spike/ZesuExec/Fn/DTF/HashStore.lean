import ZesuExec.Fn.DTF.Slot

/-!
# DTF: the `txHashList` loop's store (`DTF+0x1c2c`, programme plan S7 step 4)

Both leaves store the item's four words into the slot `p + 32 n`, set the header's length to
`n + 1`, advance the cursor past the item (`s7 += k`, `s6 -= k`, `s9 = n + 1`); leaf 0 loops
back to `DTF+0x1ba0` when list bytes are left, leaf 1 calls `toOwnedSlice` when none are.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-- Bytes `[0, n)` of the slot (region 4) are, in `S`'s writes, the frame bytes at `o + j`. -/
def slotCopy (S : SState) (o n : Nat) : Bool :=
  (List.range n).all fun j => match S.mem.find? (·.covers 4 j) with
    | some wr => decide (j - wr.off < 8) && byteAt wr.v (j - wr.off) == some (.init 0 (o + j) 1)
    | none => false

/-- A store leaf's copy of the frame bytes `bs` at `o` into the slot. -/
theorem slotCopy_sound {sh : Shape} {σ : Sig} {m m' : Machine} {S : SState} {n o : Nat}
    (hx : sh.extra = [slotR n]) (hm' : Match (envOf sh σ m) S m') (h4 : 4 < S.regions.length)
    (hsc : slotCopy S o n = true) {bs : List Byte} (hl : bs.length = n)
    (hb : BytesAt m (σ.fr + w o) bs) : BytesAt m' (m.reg 10) bs := by
  intro j hj
  have h1 := List.all_eq_true.mp hsc j (List.mem_range.mpr (by omega))
  have hm := hm'.mem 4 j h4 (by rw [env_size4 _ hx]; simp only [Option.getD_some]; omega)
  rw [env_base4 _ hx] at hm
  rw [hm]
  unfold memByte
  cases hf : S.mem.find? (·.covers 4 j) with
  | none => simp [hf] at h1
  | some wr =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 ⊢
    rw [byteAt_sound h1.2 h1.1]
    simp only [Sym.eval]
    rw [byteOf_byteList (by decide) (by decide)]
    have := hb j hj
    rw [show σ.fr + w o + BitVec.ofNat 64 j = σ.fr + BitVec.ofNat 64 (o + j + 0) by
      simp only [w, Nat.add_zero]; rw [add_add_ofNat]] at this
    simp only [Env.byte0, envOf, entryEnv, regionsOf, List.cons_append, List.getD_cons_zero, this,
      Option.getD_some]

/-- The source's facts at the store cut `DTF+0x1c2c`. -/
theorem store_src {σ : Sig} {m : Machine} (hA : (mkCut (table[110]!)).A σ m) :
    Common σ m ∧ ArmOk σ (table[110]!).arms ∧ RestOk σ m (table[110]!).rest ∧
      SlotOk σ m 32 ∧ (∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ HashItem σ m Xl 1 ∧
        BufsOk σ m Xo (cutBufs (table[110]!).pc)) ∧ HashSlot σ m ∧
      ChecksOk σ (chkCount (table[110]!).rest) ∧ FieldsOk σ m (cutFields (table[110]!).pc) := by
  have hne : (table[110]!).pc ≠ entry := by decide
  simp only [mkCut, if_neg hne, ACut, show (table[110]!).site = none by decide, reduceCtorEq,
    false_and, exists_false, or_false] at hA
  obtain ⟨-, -, hcm, -, harm, hrst, ⟨L, Xo, Xl, hlive, hex, hb⟩, -, hchk, hfs⟩ := hA
  rw [show (table[110]!).pc = addr% DTF + 0x1c2c by decide] at hex
  simp only [Extra] at hex
  exact ⟨hcm, harm, hrst, hex.1, ⟨L, Xo, Xl, hlive, hex.2.1, hb⟩, hex.2.2, hchk, hfs⟩

/-- What a store leaf leaves: the loop after `n + 1` hashes, `Common`, the `rest` words. -/
theorem store_out {σ : Sig} {m m' : Machine} {l : Leaf}
    (hreg : l.S.regions = baseRegions ++ [slotR 32]) (hlow : writesLowS l.S = true)
    (hsc : slotCopy l.S 656 32 = true)
    (h23 : l.S.reg 23 = .bin .add (.bin .add (.ptr 3 0) (.var 55)) (.var 20))
    (h22 : l.S.reg 22 = .bin .sub (.var 22) (.var 20))
    (h25 : l.S.reg 25 = .bin .add (.var 25) (.lit 1))
    (h608 : readConst l.S 0 608 8 = .bin .add (.var 25) (.lit 1))
    (h600 : readConst l.S 0 600 8 = readConst (table[110]!).shape.S 0 600 8)
    (h616 : readConst l.S 0 616 8 = readConst (table[110]!).shape.S 0 616 8)
    (h336 : readConst l.S 0 336 8 = readConst (table[110]!).shape.S 0 336 8)
    (h344 : readConst l.S 0 344 8 = readConst (table[110]!).shape.S 0 344 8)
    (hA : (mkCut (table[110]!)).A σ m)
    (hm' : Match (envOf (table[110]!).shape σ m) l.S m')
    (hso : SameOutside (InWritable (envOf (table[110]!).shape σ m) (table[110]!).shape.S) m m')
    {bs : List BufRow} (hrk : rowsKept (table[110]!).shape.S l.S (cutBufs (table[110]!).pc) bs = true) :
    ∃ L Xo Xl, Live σ m' L (Xo ++ Xl) ∧ BufsOk σ m' Xo bs ∧ ∃ c h p n j k, HashList σ c h p ∧
      skip (n + 1) (TX.itemPayload (σ.payload.drop c) h p) = some (j + k) ∧ n + 1 ≤ j + k ∧
      32 ≤ k ∧ j + k ≤ p ∧ c + h + p ≤ σ.len ∧ m.reg 22 = w (p - j) ∧
      (Sym.bin .sub (.var 22) (.var 20)).eval (envOf (table[110]!).shape σ m) = w (p - (j + k)) ∧
      m'.reg 23 = σ.inp + w (c + h + (j + k)) ∧ m'.reg 22 = w (p - (j + k)) ∧
      m'.reg 25 = w (n + 1) ∧
      ListHdr σ m' Xl 0x258 (n + 1) 0 (itemsBytes (n + 1) (TX.itemPayload (σ.payload.drop c) h p)) ∧
      Common σ m' ∧
      m'.load (σ.fr + w 336) 8 = m.load (σ.fr + w 336) 8 ∧
      m'.load (σ.fr + w 344) 8 = m.load (σ.fr + w 344) 8 ∧
      HashesOk (TX.itemPayload (σ.payload.drop c) h p) (n + 1) := by
  have hcut : CutOK (vcPlan img) (mkCut (table[110]!)) := (DTF.cut_1c2c img)
  obtain ⟨hwf, hm, -, -⟩ := hcut σ m hA
  simp only [mkCut] at hwf hm
  have hx : (table[110]!).shape.extra = [slotR 32] := by decide
  have hS : (table[110]!).shape.S.regions = baseRegions ++ [slotR 32] := by decide
  obtain ⟨hcm, harm, -, hslot, ⟨L, Xo, Xl, hlive, hit, hb⟩, hhs, -⟩ := store_src hA
  obtain ⟨c, h, p, n, j, k, hl, hsk, hsk1, hnk, hk32, r23, r22, r25, r20, hdr, hok, hcp⟩ := hit
  have hpre := hcm.2.1
  have hle := hashList_le hpre (arm3 harm (by decide)) hl
  have hjk : j + k ≤ p := by
    have := skip_le hsk1
    simp only [TX.itemPayload, List.length_take, List.length_drop] at this
    omega
  have hn32 : n < 2 ^ 32 := by have := len_lt32 hpre; omega
  have hlen32 := len_lt32 hpre
  have hwf' : Env.WF (envOf (table[110]!).shape σ m) l.S := wf_of_regions hwf (hreg.trans hS.symm)
  have hR0 : l.S.regions[0]? = some frameR := by rw [hreg]; rfl
  have hR0s : (table[110]!).shape.S.regions[0]? = some frameR := by rw [hS]; rfl
  have hp : Preserved m m' := preserved_of_leaf hwf hm' (Nat.le_of_eq (by rw [hS, hreg])) hso
  obtain ⟨p0, cap, l0, l8, l16, hnr, hp0, hbuf, hlen, hbb⟩ := hdr
  obtain ⟨p1, lp1, h10⟩ := hhs
  rw [l0, Option.some.injEq] at lp1
  subst lp1
  have hmem := List.mem_append_right Xo (hbuf (by omega))
  have hram := (hlive.2.2 _ hmem).2.1
  simp only at hram
  unfold RamRange Layout.ramHi at hram
  have h32n : (32 : Word) * w n = w (32 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : Word).toNat = 32 from rfl]
    omega
  have hin : ∀ a, InRange (m.reg 10) 32 a → InLive L a := fun a ha =>
    ⟨(p0, cap.toNat * 32), hlive.2.1.symm.subset (List.mem_append_right _ hmem), by
      rw [h10, r25, h32n] at ha
      simp only [InRange] at ha ⊢
      rw [toNat_add_ofNat (by omega)] at ha
      omega⟩
  obtain ⟨hcm', hlive'⟩ := common_slot hcm hS hx hp hm' (by rw [hreg]; decide) hso hlow hslot
    hlive hin
  have hk : XoKept Xo m m' := slot_xoKept hcm hS hx hso hslot hlive fun a ha =>
    ⟨(p0, cap.toNat * 32), hbuf (by omega), by
      rw [h10, r25, h32n] at ha
      simp only [InRange] at ha ⊢
      rw [toNat_add_ofNat (by omega)] at ha
      omega⟩
  have hbs := rowsKept_sound hwf hm hR0s hwf' hm' hR0 hk hb hrk
  have hb0 := env_base0 (table[110]!).shape σ m
  have hs0 := envOf_size0 (table[110]!).shape σ m
  have k600 := slot_word_keep hwf hm hR0s hwf' hm' hR0 hb0 hs0 (o := 600) (by decide) h600
  have k616 := slot_word_keep hwf hm hR0s hwf' hm' hR0 hb0 hs0 (o := 616) (by decide) h616
  have k336 := slot_word_keep hwf hm hR0s hwf' hm' hR0 hb0 hs0 (o := 336) (by decide) h336
  have k344 := slot_word_keep hwf hm hR0s hwf' hm' hR0 hb0 hs0 (o := 344) (by decide) h344
  have w608 := slot_word hwf' hm' hR0 hb0 hs0 (o := 608) (by decide) h608
  have hv : ∀ i, i < 32 → (Sym.var i).eval (envOf (table[110]!).shape σ m) =
      m.reg (Fin.ofNat 32 i) := fun i hi => by simp [Sym.eval, envOf, hi]
  have hreg' : ∀ i : Fin 32, m'.reg i =
      (l.S.reg i.val).eval (envOf (table[110]!).shape σ m) := fun i => (hm'.regs i).symm
  have hk64 : k < 2 ^ 64 := by omega
  have hsub : m.reg 22 - m.reg 20 = w (p - (j + k)) := by
    rw [r22, r20]
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e25 : m.reg 25 + 1 = w (n + 1) := by
    rw [r25]; simp only [w]; rw [BitVec.ofNat_add]; rfl
  refine ⟨L, Xo, Xl, hlive', hbs, c, h, p, n, j, k, hl, hsk1, hnk, hk32, hjk, hle, r22, ?_, ?_, ?_, ?_,
    ?_, hcm', k336, k344, hok⟩
  · simp only [Sym.eval_bin, BinOp.eval, hv 22 (by decide), hv 20 (by decide)]
    exact hsub
  · rw [hreg' 23, show (23 : Fin 32).val = 23 from rfl, h23]
    have hv55 : (Sym.var 55).eval (envOf (table[110]!).shape σ m) = m.reg 23 - σ.inp := by
      simp [Sym.eval, envOf]
    have hp3 : (Sym.ptr 3 0).eval (envOf (table[110]!).shape σ m) = σ.inp := by
      simp only [Sym.eval, env_base3]; simp
    simp only [Sym.eval_bin, BinOp.eval, hv 20 (by decide), hv55, hp3]
    rw [show (Fin.ofNat 32 20 : Fin 32) = 20 from rfl, r23, r20]
    rw [show σ.inp + w (c + h + j) - σ.inp = w (c + h + j) by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    simp only [w]; rw [add_add_ofNat, Nat.add_assoc (c + h)]
  · rw [hreg' 22, show (22 : Fin 32).val = 22 from rfl, h22]
    simp only [Sym.eval_bin, BinOp.eval, hv 22 (by decide), hv 20 (by decide)]
    exact hsub
  · rw [hreg' 25, show (25 : Fin 32).val = 25 from rfl, h25]
    simp only [Sym.eval_bin, BinOp.eval, hv 25 (by decide), Sym.eval_lit]
    exact e25
  · refine ⟨p0, cap, by rw [k600]; exact l0, ?_, by rw [k616]; exact l16, by omega, hp0, hbuf,
      itemsBytes_len hok, ?_⟩
    · rw [show (0x258 + 8 : Nat) = 608 from rfl, w608]
      simp only [Sym.eval_bin, BinOp.eval, hv 25 (by decide), Sym.eval_lit]
      rw [← e25]
      rfl
    -- the first `n` payloads kept, the item's copied into the slot `p + 32 n`
    have hslotB := slotCopy_sound hx hm' (by rw [hreg]; decide) hsc (item_len hok) hcp
    have hkeepB : ∀ i < n * 32, m'.mem (p0 + BitVec.ofNat 64 i) = m.mem (p0 + BitVec.ofNat 64 i) :=
      fun i hi => hso _ fun hw => by
        have hin : InRange p0 (cap.toNat * 32) (p0 + BitVec.ofNat 64 i) := by
          simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
        rcases inWritable_slot hcm.2.1 hS hx hslot.1 hw with h' | h'
        · exact owned_not_priv hcm.2.1 h' (blk_gpriv hlive hmem hin)
        · rw [h10, r25, h32n] at h'
          simp only [InRange] at h'
          rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at h'
          omega
    rw [itemsBytes_split hsk hok]
    refine bytesAt_append (fun i hi => ?_) ?_
    · rw [hkeepB i (by rw [hlen] at hi; exact hi)]; exact hbb i hi
    · rw [show p0 + w (itemsBytes n (TX.itemPayload (σ.payload.drop c) h p)).length = m.reg 10 by
        rw [hlen, h10, r25, h32n, Nat.mul_comm]]
      exact hslotB

/-- List bytes left after the item (`DTF+0x1c2c`, leaf 0): back to the loop head. -/
theorem DTF.leaf_1c2c_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[110]! (((DTF.plan img).leaves addr% DTF + 0x1c2c)[0]!) := by
  intro img
  show LeafGoal (vcPlan img) (mkCut (table[110]!)) ((leavesAt addr% DTF + 0x1c2c)[0]!)
  have hcut : CutOK (vcPlan img) (mkCut (table[110]!)) := (DTF.cut_1c2c img)
  have hob : ((leavesAt addr% DTF + 0x1c2c)[0]!).obligs = [] := by decide
  have hexit : ((leavesAt addr% DTF + 0x1c2c)[0]!).exit = .at addr% DTF + 0x1ba0 := by decide
  have hsteps : ((leavesAt addr% DTF + 0x1c2c)[0]!).S.steps - (table[110]!).shape.S.steps = 13 := by
    decide
  have hreg : ((leavesAt addr% DTF + 0x1c2c)[0]!).S.regions = baseRegions ++ [slotR 32] := by decide
  have hS : (table[110]!).shape.S.regions = baseRegions ++ [slotR 32] := by decide
  have hne' : (table[107]!).pc ≠ entry := by decide
  have hrest0 : (table[110]!).rest = [⟨.slot 0x150, false, 11⟩, ⟨.slot 0x158, true, 11⟩] := by
    decide
  have hrest : (table[107]!).rest = (table[110]!).rest := by decide
  intro σ m hA hc
  obtain ⟨hwf, hm, -, -⟩ := hcut σ m hA
  simp only [mkCut] at hwf hm hc
  refine ⟨fun o ho => (by rw [hob] at ho; cases ho), ?_, fun m' hm' hexok hso => ?_⟩
  · show ((leavesAt addr% DTF + 0x1c2c)[0]!).S.steps - (table[110]!).shape.S.steps ≤
      budgetOf (table[110]!) σ m
    unfold budgetOf
    rw [hsteps, show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl]
    omega
  simp only [mkCut] at hm' hso
  rw [hexit] at hexok ⊢
  simp only [ExitOk] at hexok
  obtain ⟨L, Xo, Xl, hlive', hbs, c, h, p, n, j, k, hl, hsk1, hnk, hk32, hjk, hle, r22, hsub, e23,
    e22, e25, hdr, hcm', k336, k344, hok⟩ := store_out hreg (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA hm'
      hso
      (bs := cutBufs (table[107]!).pc) (by decide)
  obtain ⟨-, harm, hrst, -, -, -, hchk, hfs⟩ := store_src hA
  have hcond := hc _ (show SBool.ne (.bin .sub (.var 22) (.var 20)) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, hsub, bne_iff_ne, ne_eq] at hcond
  have hwf' := wf_of_regions hwf (hreg.trans hS.symm)
  have hR0 : ((leavesAt addr% DTF + 0x1c2c)[0]!).S.regions[0]? = some frameR := by rw [hreg]; rfl
  have hloop : HashLoop σ m' Xl :=
    ⟨c, h, p, n + 1, j + k, hl, hsk1, hnk, e23, e22, e25, hdr, hok⟩
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  refine ExitGoal.at_cut rfl ⟨mkCut (table[107]!),
    List.mem_map_of_mem (targetOf_spec (pc := addr% DTF + 0x1ba0) (d' := table[107]!) rfl).1, ?_, ?_, ?_⟩
  · rw [hexok]; rfl
  · simp only [mkCut, if_neg hne', ACut]
    refine .inl ⟨by decide, by rw [hexok]; rfl, hcm', shapeOk_of_holds hwf' hm' hR0 (by decide)
      (by decide), by rw [show (table[107]!).arms = (table[110]!).arms by decide]; exact harm,
      ?_, ?_, ?_, ?_, keptCarry_sound (by decide) hwf hm (by rw [hS]; rfl) hwf' hm' hR0 harm hfs
        (by decide)⟩
    · rw [hrest, hrest0]
      rw [hrest0] at hrst
      intro r hr
      obtain ⟨c', hs', hw'⟩ := hrst r hr
      refine ⟨c', hs', ?_⟩
      rw [← hw']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp only [Loc.word, TX.wordAt, k336]
      · simp only [Loc.word, TX.wordAt, k344]
    · refine ⟨L, Xo, Xl, hlive', ?_, hbs⟩
      rw [show (table[107]!).pc = addr% DTF + 0x1ba0 by decide]; simpa [Extra] using hloop
    · rw [show budgetAt (table[107]!).pc = (2871, .list (.reg 22)) from rfl]; trivial
    · rw [show chkCount (table[107]!).rest = chkCount (table[110]!).rest by decide]; exact hchk
  · show budgetOf (table[107]!) σ m' ≤ budgetOf (table[110]!) σ m -
      (((leavesAt addr% DTF + 0x1c2c)[0]!).S.steps - (table[110]!).shape.S.steps)
    rw [hsteps]
    unfold budgetOf restLen
    rw [show budgetAt (table[107]!).pc = (2871, .list (.reg 22)) from rfl,
      show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl,
      show (table[107]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide,
      show (table[110]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide]
    simp only [innerOf, Loc.word, TX.wordAt, k344]
    rw [show (Fin.ofNat 32 22 : Fin 32) = 22 from rfl, e22, r22]
    simp only [w, BitVec.toNat_ofNat]
    have : p - (j + k) ≠ 0 := fun h0 => hcond (by rw [h0]; rfl)
    omega

/-- The list payload used up (`DTF+0x1c2c`, leaf 1): `toOwnedSlice` on the header. -/
theorem DTF.leaf_1c2c_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[110]! (((DTF.plan img).leaves addr% DTF + 0x1c2c)[1]!) := by
  intro img
  show LeafGoal (vcPlan img) (mkCut (table[110]!)) ((leavesAt addr% DTF + 0x1c2c)[1]!)
  have hcut : CutOK (vcPlan img) (mkCut (table[110]!)) := (DTF.cut_1c2c img)
  have hob : ((leavesAt addr% DTF + 0x1c2c)[1]!).obligs = [] := by decide
  have hexit : ((leavesAt addr% DTF + 0x1c2c)[1]!).exit = .call F4.entry addr% DTF + 0x1c74 := by decide
  have hsteps : ((leavesAt addr% DTF + 0x1c2c)[1]!).S.steps - (table[110]!).shape.S.steps = 18 := by
    decide
  have hreg : ((leavesAt addr% DTF + 0x1c2c)[1]!).S.regions = baseRegions ++ [slotR 32] := by decide
  have hS : (table[110]!).shape.S.regions = baseRegions ++ [slotR 32] := by decide
  have hne' : (table[111]!).pc ≠ entry := by decide
  have hrest0 : (table[110]!).rest = [⟨.slot 0x150, false, 11⟩, ⟨.slot 0x158, true, 11⟩] := by
    decide
  have hrest : (siteAt 111).rest = (table[110]!).rest := by decide
  have hkind : (siteAt 111).kind = .f4 := by decide
  have hSF : (siteAt 111).kind.SiteFine (siteAt 111) = true := by decide
  intro σ m hA hc
  obtain ⟨hwf, hm, -, -⟩ := hcut σ m hA
  simp only [mkCut] at hwf hm hc
  refine ⟨fun o ho => (by rw [hob] at ho; cases ho), ?_, fun m' hm' hexok hso => ?_⟩
  · show ((leavesAt addr% DTF + 0x1c2c)[1]!).S.steps - (table[110]!).shape.S.steps ≤
      budgetOf (table[110]!) σ m
    unfold budgetOf
    rw [hsteps, show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl]
    omega
  simp only [mkCut] at hm' hso
  rw [hexit] at hexok ⊢
  simp only [ExitOk] at hexok
  obtain ⟨L, Xo, Xl, hlive', hbs, c, h, p, n, j, k, hl, hsk1, hnk, hk32, hjk, hle, r22, hsub, e23,
    e22, e25, hdr, hcm', k336, k344, hok⟩ := store_out hreg (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA hm'
      hso
      (bs := siteBufs (table[111]!).pc) (by decide)
  obtain ⟨-, harm, hrst, -, -, -, hchk, hfs⟩ := store_src hA
  have hcond := hc _ (show SBool.eq (.bin .sub (.var 22) (.var 20)) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, hsub, beq_iff_eq] at hcond
  have hwf' := wf_of_regions hwf (hreg.trans hS.symm)
  have hR0 : ((leavesAt addr% DTF + 0x1c2c)[1]!).S.regions[0]? = some frameR := by rw [hreg]; rfl
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  -- the list payload used up: the walk over its `n + 1` hashes succeeds
  have hjkp : j + k = p := by
    have := congrArg BitVec.toNat hcond
    simp only [w, BitVec.toNat_ofNat, Sym.eval_lit] at this
    omega
  have hwalk := hash_walk_ok hcm'.2.1 (arm3 harm (by decide)) hl (n := n + 1)
    (by rw [hsk1, hjkp]) (by omega) hok
  -- the call machine
  have hr1 : m'.reg 1 = w addr% DTF + 0x1c74 := by
    rw [← hm'.regs 1]
    show (((leavesAt addr% DTF + 0x1c2c)[1]!).S.reg 1).eval _ = _
    rw [show ((leavesAt addr% DTF + 0x1c2c)[1]!).S.reg 1 = .lit addr% DTF + 0x1c74 by decide]
    rfl
  have hshp : ShapeOk σ (siteAt 111).shape m' :=
    shapeOk_of_holds hwf' hm' hR0 (by decide) (by decide)
  have hsp : m'.reg 2 = σ.fr + w 0 := hshp.1 (2, .fr 0) (by decide) _ rfl
  have hres : m'.reg 10 = σ.fr + w 0x270 := hshp.1 (10, .fr 0x270) (by decide) _ rfl
  have hhdr : m'.reg 11 = σ.fr + w 0x258 := hshp.1 (11, .fr 0x258) (by decide) _ rfl
  have hao : m'.reg 12 = σ.ao + w 0 := hshp.1 (12, .ao 0) (by decide) _ rfl
  have hra : RetAligned m' := by unfold RetAligned; rw [hr1]; decide
  obtain ⟨items, hpre4, hbuf⟩ : ∃ items, ToOwned.PreAt img F4.elemBytes σ.A L items m' ∧
      BufOwn Xl (ToOwned.listPtr m') (ToOwned.listCap m') :=
    ⟨_, f4_pre_dtf hcm' hsp hres hhdr hao (by decide) (by decide) (by decide) (by decide)
      (by decide) hlive' hdr hra⟩
  have hidx : IdxOk (siteAt 111).kind (table[111]!).pc σ (L, items, ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive', ?_, ?_, hbs⟩
    · rw [hkind]; exact hpre4
    · rw [hkind]; exact ⟨rfl, hbuf⟩
    · rw [show (table[111]!).pc = addr% DTF + 0x1c74 by decide]
      simp only [SiteX, Nat.reduceEqDiff, if_false, if_true]
      exact ⟨c, h, p, n + 1, hl, by rw [hsk1, hjkp], hok, hdr⟩
  have hrst' : RestOk σ m' (siteAt 111).rest := by
    rw [hrest, hrest0]
    rw [hrest0] at hrst
    intro r hr
    obtain ⟨c', hs', hw'⟩ := hrst r hr
    refine ⟨c', hs', ?_⟩
    rw [← hw']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [Loc.word, TX.wordAt, k336]
    · simp only [Loc.word, TX.wordAt, k344]
  have harm' : ArmOk σ (siteAt 111).arms := by
    rw [show (siteAt 111).arms = (table[110]!).arms by decide]; exact harm
  have hsite : SiteA (siteAt 111) (table[111]!).pc σ (L, items, ⟨[], []⟩) m' := by
    rw [show (table[111]!).pc = addr% DTF + 0x1c74 by decide]
    refine ⟨hr1, hcm', hshp, harm', hrst', hidx,
      fieldsOk_filter (fun f => f.v != .hwalk 10)
        (keptCarry_sound (by decide) hwf hm (by rw [hS]; rfl) hwf' hm' hR0 harm hfs (by decide))
        (hwalk_fields hwalk_sel hl (hwalk.imp fun _ h => h.1)), ?_⟩
    · rw [show chkCount (siteAt 111).rest = chkCount (table[110]!).rest by decide]; exact hchk
  refine ⟨calleeOf (siteAt 111).kind, (L, items, ⟨[], []⟩), ?_, ?_, hidx.1, fun m'' hpost => ?_⟩
  · show calleeAt addr% DTF + 0x1c74 = _
    unfold calleeAt
    rw [show table.find? (·.pc = addr% DTF + 0x1c74) = targetOf (table[111]!).pc from rfl,
      show targetOf (table[111]!).pc = some (table[111]!) from rfl]
    rfl
  · rw [hexok, hkind]; rfl
  obtain ⟨hret, -, hkeep⟩ := ret_common hSF hsite hpost
  have hpc'' : m''.pc.toNat = addr% DTF + 0x1c74 := by rw [hret.1, hr1]; decide
  refine ⟨mkCut (table[111]!),
    List.mem_map_of_mem (targetOf_spec (pc := addr% DTF + 0x1c74) (d' := table[111]!) rfl).1,
    by simp only [mkCut]; decide, hpc'', ?_, ?_⟩
  · simp only [mkCut, if_neg hne', ACut]
    exact .inr ⟨siteAt 111, rfl, m', _, hsite, hpost⟩
  -- the budget: no list bytes left
  have k344' := hkeep 344 (by decide) (by decide)
  show (siteAt 111).kind.bound + budgetOf (table[111]!) σ m'' ≤ budgetOf (table[110]!) σ m -
    (((leavesAt addr% DTF + 0x1c2c)[1]!).S.steps - (table[110]!).shape.S.steps)
  rw [hsteps, show (siteAt 111).kind.bound = 194 by decide]
  unfold budgetOf restLen
  rw [show budgetAt (table[111]!).pc = (2352, .none) from rfl,
    show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl,
    show (table[111]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide,
    show (table[110]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide]
  simp only [innerOf, Loc.word, TX.wordAt]
  rw [show (0x158 : Nat) = 344 from rfl, k344', k344]
  omega

end ZesuExec.Fn.DTF
