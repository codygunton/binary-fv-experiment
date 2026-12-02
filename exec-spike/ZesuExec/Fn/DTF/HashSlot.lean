import ZesuExec.Fn.DTF.HashF1

/-!
# DTF: the `txHashList` loop after `ensureTotalCapacity` (programme plan S7 step 4)

At `DTF+0x1c10` F1 has returned: the header has room for one more element (kept, or a grown
buffer that replaced the old one in DTF's blocks), or F1 failed with `OutOfMemory` (`a0 = 2`).
Leaf 1 (no error) loads the slot `p + 32 n` and goes to the store cut `DTF+0x1c2c`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## List headers in F1's terms -/

theorem fr_add8 (σ : Sig) (o : Nat) : σ.fr + w o + 8 = σ.fr + w (o + 8) := by
  rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl]; simp only [w]; rw [add_add_ofNat]

theorem fr_add16 (σ : Sig) (o : Nat) : σ.fr + w o + 16 = σ.fr + w (o + 16) := by
  rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl]; simp only [w]; rw [add_add_ofNat]

theorem hdr_words {σ : Sig} {m : Machine} {o : Nat} {p n cap : Word}
    (l0 : m.load (σ.fr + w o) 8 = some p) (l8 : m.load (σ.fr + w (o + 8)) 8 = some n)
    (l16 : m.load (σ.fr + w (o + 16)) 8 = some cap) :
    F1.wordAt m (σ.fr + w o) = p ∧ F1.wordAt m (σ.fr + w o + 8) = n ∧
      F1.wordAt m (σ.fr + w o + 16) = cap :=
  ⟨by simp [F1.wordAt, l0], by rw [fr_add8]; simp [F1.wordAt, l8],
    by rw [fr_add16]; simp [F1.wordAt, l16]⟩

/-- A header F1 reports, with `n` elements holding `bs` and room for one more. -/
theorem hdr_of_is {σ : Sig} {m : Machine} {o n : Nat} {p cap : Word}
    (hH : F1.HeaderIs m (σ.fr + w o) p (w n) cap) (hn : n + 1 ≤ cap.toNat) (hp : 0 < p.toNat)
    {Xl : List (Word × Nat)} (hb : BufOwn Xl p cap) {bs : List Byte} (hl : bs.length = n * 32)
    (hbs : BytesAt m p bs) : ListHdr σ m Xl o n 1 bs := by
  obtain ⟨l0, l8, l16⟩ := hH
  exact ⟨p, cap, l0, by rw [← fr_add8]; exact l8, by rw [← fr_add16]; exact l16, hn, hp, hb, hl,
    hbs⟩

/-- The slot after the `n` elements of a header with room for one more: RAM, present, carved
from the allocator's private memory, inside the buffer (a block of `Xl`). -/
theorem hdr_slot {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) {o n : Nat} {bs : List Byte} (hh : ListHdr σ m Xl o n 1 bs)
    {a : Word} (ha : ∀ p, m.load (σ.fr + w o) 8 = some p → a = p + w (32 * n)) :
    RamRange a 32 ∧ Present m a 32 ∧ (∀ b, InRange a 32 b → σ.A.Priv σ.g.L b) ∧
      ∃ c ∈ Xl, ∀ b, InRange a 32 b → InRange c.1 c.2 b := by
  obtain ⟨p, cap, l0, -, -, hnr, -, hb, -⟩ := hh
  rw [ha p l0]
  have hmemXl := hb (by omega)
  have hmem := List.mem_append_right Xo hmemXl
  obtain ⟨-, hram, hpriv⟩ := hlive.2.2 _ hmem
  have hmemL : (p, cap.toNat * 32) ∈ L := hlive.2.1.symm.subset (List.mem_append_right _ hmem)
  have hpres := ((σ.A.live_ok L m hlive.1).2 _ hmemL).2
  simp only at hram
  unfold RamRange Layout.ramHi at hram
  have hpa : (p + w (32 * n)).toNat = p.toNat + 32 * n := toNat_add_ofNat (by omega)
  have hin : ∀ b, InRange (p + w (32 * n)) 32 b → InRange p (cap.toNat * 32) b := fun b hb' => by
    simp only [InRange] at hb' ⊢; rw [hpa] at hb'; omega
  refine ⟨⟨by unfold Layout.ramLo at *; omega, by unfold Layout.ramHi; omega⟩, fun j hj => ?_,
    fun b hb' => hpriv b (hin b hb'), _, hmemXl, hin⟩
  rw [show p + w (32 * n) + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (32 * n + j) by
    simp only [w]; rw [add_add_ofNat]]
  exact hpres _ (by simp only; omega)

/-! ## The return from `ensureTotalCapacity` -/

/-- At `DTF+0x1c10`: F1 failed with `OutOfMemory`, or the loop state with room for the item and
its live list (the buffer kept, or grown into a new block of `Xl`). -/
theorem hash_f1 {σ : Sig} {m : Machine} (hA : (mkCut (table[109]!)).A σ m) :
    m.reg 10 = 2 ∨ ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[109]!) σ m Xo ∧
      HashItem σ m Xl 1 := by
  have hpc : (table[109]!).pc ≠ entry := by decide
  simp only [mkCut, if_neg hpc, ACut] at hA
  rcases hA with ⟨h, -⟩ | ⟨s, hs, mc, x, hsite, hpost⟩
  · exact absurd h (by decide)
  have hs' : s = siteAt 109 := by
    show s = ((table[109]!).site).getD default; rw [hs]; rfl
  subst hs'
  have hkind : (siteAt 109).kind = .f1 := by decide
  have hSF : (siteAt 109).kind.SiteFine (siteAt 109) = true := by decide
  obtain ⟨hret, hcm, hkeep⟩ := ret_common hSF hsite hpost
  have hc := hsite.2.1
  have hpre := hc.2.1
  have h3 : σ.t = 3 := arm3 hsite.2.2.2.1 (by decide)
  obtain ⟨L, Xo, Xl, hlive, hix, hsx, hb⟩ := hsite.2.2.2.2.2.1.2
  have hsh : SrcHeap (table[109]!) σ m Xo := by
    obtain ⟨L', Xo', Xl', hl', hsb, hX⟩ := srcBufs_ret hs (by decide) hSF hsite hpost hlive hix hb
    obtain rfl : Xo' = Xo := hX (.inl (by rw [hkind]; decide))
    exact ⟨⟨L', Xl', hl'⟩, hsb⟩
  rw [show (table[109]!).pc = addr% DTF + 0x1c10 by decide] at hsx
  simp only [SiteX, show (addr% DTF + 0x1c10 : Nat) ≠ addr% DTF + 0x1bb4 by decide, if_false, if_true] at hsx
  obtain ⟨⟨c, h, p, n, j, k, hl, hsk, hsk1, hnk, hk32, r23, r22, r25, r20, hdr, hok, hcp⟩, a12⟩ :=
    hsx
  have hpre1 := hsite.2.2.2.2.2.1.1
  replace hpre1 : F1.PreAt img σ.A x.1 x.2.1 mc := by rw [hkind] at hpre1; exact hpre1
  have hil := hpre1.2.2.2.2.2.2.2.1
  have hib := hpre1.2.2.2.2.2.2.2.2.2.2.1
  rw [hkind] at hix
  obtain ⟨hL, hbuf⟩ : x.1 = L ∧ BufOwn Xl (F1.wordAt mc (mc.reg 10))
    (F1.wordAt mc (mc.reg 10 + 16)) := hix
  obtain ⟨hq, -⟩ := hpost
  replace hq : F1.PostKeepAt img σ.A x.1 x.2.1 mc m := by rw [hkind] at hq; exact hq
  rw [hL] at hq
  obtain ⟨⟨-, -, hbr⟩, hkB⟩ := hq
  have hhdr : mc.reg 10 = σ.fr + w 0x258 := hsite.2.2.1.1 (10, .fr 0x258) (by decide) _ rfl
  obtain ⟨p0, cap, l0, l8, l16, -, hp0, -, hlen, hbs⟩ := hdr
  obtain ⟨ep, en, ec⟩ := hdr_words l0 l8 l16
  -- F1's items are the header's bytes; the item's copy at `S-0xe0` survives F1
  have hn64 : (w n).toNat = n := by
    have := len_lt32 hpre
    have := hashList_le hpre h3 hl
    have := skip_le hsk1
    simp only [TX.itemPayload, List.length_take, List.length_drop] at this
    simp only [w, BitVec.toNat_ofNat]; omega
  rw [hhdr, ep] at hib
  rw [hhdr, en, hn64] at hil
  have hxe : x.2.1 = itemsBytes n (TX.itemPayload (σ.payload.drop c) h p) :=
    bytes_unique hib hbs (by rw [hil, hlen]; rfl)
  have hcp' := frame_bytes_keep hc.avail hcm.avail (o := 656) (by decide)
    (fun q hq => by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
        exact hkeep _ (by decide) (by decide))
    (Nat.le_of_eq (item_len hok)) hcp
  have hle := hashList_le hpre h3 hl
  have hjk : j + k ≤ p := by
    have := skip_le hsk1
    simp only [TX.itemPayload, List.length_take, List.length_drop] at this
    omega
  have hn32 : n + 1 < 2 ^ 32 := by have := len_lt32 hpre; omega
  have hreq : (mc.reg 12).toNat = n + 1 := by
    rw [a12, r25]
    show (BitVec.ofNat 64 n + BitVec.ofNat 64 1).toNat = n + 1
    rw [← BitVec.ofNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [hhdr, ep, en, ec, hreq] at hbr
  rw [hreq, hhdr, ec, ep, hxe] at hkB
  rw [hhdr, ep, ec] at hbuf
  have e23 : m.reg 23 = mc.reg 23 := hret.2 23 (by decide)
  have e22 : m.reg 22 = mc.reg 22 := hret.2 22 (by decide)
  have e25 : m.reg 25 = mc.reg 25 := hret.2 25 (by decide)
  have e20 : m.reg 20 = mc.reg 20 := hret.2 20 (by decide)
  split at hbr
  · next hle' =>
    obtain ⟨-, hH, hheap, -⟩ := hbr
    exact .inr ⟨L, Xo, Xl, ⟨hheap, hlive.2.1, hlive.2.2⟩, hsh, c, h, p, n, j, k, hl, hsk, hsk1, hnk,
      hk32, e23.trans r23, e22.trans r22, e25.trans r25, e20.trans r20,
      hdr_of_is hH (by omega) hp0 hbuf hlen (hkB hle'), hok, hcp'⟩
  · rcases hbr with ⟨-, p', hH, hp', hR', hbp, hheap', -⟩ | ⟨h2, -⟩
    · have hpos : 0 < F1.grown (n + 1) * F1.elemBytes := by unfold F1.grown F1.elemBytes; omega
      have hg : (BitVec.ofNat 64 (F1.grown (n + 1))).toNat = F1.grown (n + 1) := by
        simp only [BitVec.toNat_ofNat]; unfold F1.grown; omega
      have hlive' : ∃ L' Xl', Live σ m L' (Xo ++ Xl') ∧
          (p', F1.grown (n + 1) * F1.elemBytes) ∈ Xl' := by
        split at hheap'
        · next h0 => exact ⟨_, _, live_swapL hpre hlive (hbuf h0) hpos hR' hheap',
            List.mem_append_right _ (List.mem_singleton_self _)⟩
        · exact ⟨_, _, live_assoc (live_ext hpre hlive (B := [(p', _)])
            (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨hpos, hR'⟩)
            (List.Perm.refl _) hheap'), List.mem_append_right _ (List.mem_singleton_self _)⟩
      obtain ⟨L', Xl', hl', hmem⟩ := hlive'
      exact .inr ⟨L', Xo, Xl', hl', hsh, c, h, p, n, j, k, hl, hsk, hsk1, hnk, hk32, e23.trans r23,
        e22.trans r22, e25.trans r25, e20.trans r20,
        hdr_of_is hH (by rw [hg]; unfold F1.grown; omega) hp' (fun _ => by rw [hg]; exact hmem)
        hlen (by rw [← hxe]; exact hbp), hok, hcp'⟩
    · exact .inl h2

/-- No error from F1 (`DTF+0x1c10`, leaf 1): the slot `p + 32 n`, then the store cut. -/
theorem DTF.leaf_1c10_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[109]! (((DTF.plan img).leaves addr% DTF + 0x1c10)[1]!) := by
  intro img
  refine leaf_at_x (table[109]!) (table[110]!) ((leavesAt addr% DTF + 0x1c10)[1]!) (by decide)
    (DTF.cut_1c10 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have hcond := hc _ (show SBool.eq (.bin .srl (.bin .sll (.var 10) (.lit 48)) (.lit 48)) (.lit 0)
    ∈ _ by decide)
  rcases hash_f1 hA with h2 | hit
  · exfalso
    simp only [SBool.eval, Sym.eval, BinOp.eval, envOf, show (10 : Nat) < 32 by decide, if_true,
      show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, h2, beq_iff_eq] at hcond
    exact absurd hcond (by decide)
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, k, hl, hsk, hsk1, hnk, hk32, r23, r22, r25, r20, hdr,
    hok, hcp⟩ := hit
  have hlive' := (heap_leaf C hlive).1
  have hdr' := hdr_keep C hlive (o := 0x258) (by decide) (by decide) (by decide) (by decide) hdr
  have hcp' := frame_bytes_keep C.F.common.avail (ctx_common C).avail (o := 656) (by decide)
    (fun q hq => by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
        exact ctx_load C (by decide) (by decide))
    (Nat.le_of_eq (item_len hok)) hcp
  obtain ⟨p0, -, l0, l8, -⟩ := hdr
  have hpre := C.F.common.2.1
  have hle := hashList_le hpre (arm3 C.F.arms (by decide)) hl
  have hjk : j + k ≤ p := by
    have := skip_le hsk1
    simp only [TX.itemPayload, List.length_take, List.length_drop] at this
    omega
  have hn32 : n < 2 ^ 32 := by have := len_lt32 hpre; omega
  have e10 : m'.reg 10 = p0 + w (32 * n) := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1c10)[1]!).S.reg 10 =
        .bin .add (.init 0 600 8) (.bin .sll (.init 0 608 8) (.lit 5)) by decide]
    simp only [Sym.eval_bin, BinOp.eval]
    rw [frame_init l0, frame_init (o := 608) l8]
    refine congrArg (p0 + ·) ?_
    apply BitVec.eq_of_toNat_eq
    have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    simp only [w, Sym.eval_lit, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hn,
      show 5 % 2 ^ 64 % 64 = 5 from rfl]
    omega
  have e25 : m'.reg 25 = w n := by
    rw [show (25 : Fin 32) = Fin.ofNat 32 25 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1c10)[1]!).S.reg 25 = .init 0 608 8 by decide,
      frame_init (o := 608) l8]
  have e23 := ctx_reg C (i := 23) (i' := 23) (by decide) (by decide) (by decide)
  have e22 := ctx_reg C (i := 22) (i' := 22) (by decide) (by decide) (by decide)
  have e20 := ctx_reg C (i := 20) (i' := 20) (by decide) (by decide) (by decide)
  obtain ⟨hs1, hs2, hs3, -⟩ := hdr_slot hlive' hdr' (a := m'.reg 10) fun p' hl0 => by
    rw [ctx_load C (by decide) (by decide), l0, Option.some.injEq] at hl0
    rw [e10, hl0]
  have hitem : HashItem σ m' Xl 1 := ⟨c, h, p, n, j, k, hl, hsk, hsk1, hnk, hk32, e23.trans r23,
    e22.trans r22, e25, e20.trans r20, hdr', hok, hcp'⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨L, Xo, Xl, hlive', ?_, .inl hsh⟩
    rw [show (table[110]!).pc = addr% DTF + 0x1c2c by decide]
    simp only [Extra]
    refine ⟨⟨hs1, hs2, hs3⟩, hitem, p0, by rw [ctx_load C (by decide) (by decide)]; exact l0, ?_⟩
    rw [e10, e25]
    refine congrArg (p0 + ·) ?_
    apply BitVec.eq_of_toNat_eq
    have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    simp only [w, BitVec.toNat_mul, BitVec.toNat_ofNat, hn, show (32 : Word).toNat = 32 from rfl]
  · rw [show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl]; trivial
  unfold budgetOf restLen
  rw [show budgetAt (table[110]!).pc = (2564, .list (.reg 22)) from rfl,
    show budgetAt (table[109]!).pc = (2571, .list (.reg 22)) from rfl,
    show (table[110]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide,
    show (table[109]!).rest.find? (·.len) = some ⟨.slot 0x158, true, 11⟩ by decide,
    show ((leavesAt addr% DTF + 0x1c10)[1]!).S.steps - (table[109]!).shape.S.steps = 7 by decide]
  simp only [innerOf, Loc.word]
  rw [ctx_slot C (o := 0x158) (by decide) (by decide), e22]
  omega

end ZesuExec.Fn.DTF
