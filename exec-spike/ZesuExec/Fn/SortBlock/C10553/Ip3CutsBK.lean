import ZesuExec.Fn.SortBlock.C10553.IpLeafLib

/-!
# `sort.block.block__anon_10553`: the pair loop's byte-loop cut lemmas (S28 sitting 11)

The 17 cuts of P3 whose start state is a byte loop (`SBK`; `SB1` at `b450b`): `i3_cut_bk` /
`i3_cut_b1` with the two current bytes read off the phase's registers (`ip_byte`) and their bounds
from the pair's facts (`PairOk`, `RollOk`, `pair_bounds`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Helpers -/

/-- Block `k < n` of `A` ends at or before `mA`. -/
theorem blk_end {P : RPar} {k : Nat} (hk : k < P.n) (hK : 0 < P.K) (haA : P.a ≤ P.mA) :
    P.a + P.f + k * P.K + P.K ≤ P.mA := by
  have h1 := Nat.div_add_mod (P.mA - P.a) P.K
  have h2 : (k + 1) * P.K ≤ P.n * P.K := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, Nat.one_mul] at h2
  simp only [RPar.n, RPar.f] at *
  rw [Nat.mul_comm] at h1
  omega

/-- Item byte `E·e + k` of the items, distinct from `E·e' + k` for `e ≠ e'`. -/
theorem byte_ne {e e' k : Nat} (h : e ≠ e') : cfg.E * e + k ≠ cfg.E * e' + k := by
  rw [cfgE]; omega

theorem B10553.cut_4114 : CutOK B10553.plan B10553.plan.cuts[373]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .afe4) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, G, ⟨-, -, hok⟩, hG, -, -, hx10, hx11⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, r13, r14, r15, -⟩ := hR
  have hpe := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨-, -, -, -, -, hK, haA, hAe, hna, -⟩ := hok
  have hb := blk_end hx10 hK haA
  have hne : x 10 ≠ xa m x + xf m x + x 10 * xK m x := by
    simp only [xa, xf, xK, xn, xP, rp, RPar.n, RPar.f] at hx10 hna ⊢; omega
  have h1 : xa m x + xf m x + x 10 * xK m x < len m := by
    simp only [xe, xa, xf, xK, xmA, xn, xP, rp, RPar.n, RPar.f] at hb hpe hAe ⊢; omega
  have h2 : x 10 < len m := by
    simp only [xe, xa, xf, xK, xmA, xn, xP, rp, RPar.n, RPar.f] at hx10 hna hpe hAe haA ⊢; omega
  refine ⟨cfg.E * (xa m x + xf m x + x 10 * xK m x) + x 11, cfg.E * x 10 + x 11, G,
    Rotate.elem_lt h1 hx11, Rotate.elem_lt h2 hx11, byte_ne (Ne.symm hne), hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r14, r13, ip_byte]
  · simp only [bkAddr]; rw [r15, ip_byte]

theorem B10553.cut_41cc : CutOK B10553.plan B10553.plan.cuts[377]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .b09c) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, G, ⟨-, -, hok⟩, hG, -, -, hx10, hf5, hx11⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, r14, r15, -⟩ := hR
  have hpe := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨-, -, -, -, -, hK, haA, hAe, -, -, h2e, hb2, -, -, h512⟩ := hok
  have hfK : xf m x < xK m x := Nat.mod_lt _ hK
  have hfa : xf m x ≤ xmA m x - xa m x := Nat.mod_le _ _
  have hbK := hb2 (h512 (by simp only [xf, xK, xP, rp, RPar.f] at hfK hf5 ⊢; omega))
  have h1 : xb2s m x + x 10 < len m := by
    simp only [xe, xa, xf, xK, xmA, xb2s, xP, rp, RPar.f] at hx10 hf5 hpe hAe haA h2e hbK hfK hfa ⊢
    omega
  have h2 : xa m x + x 10 < len m := by
    simp only [xe, xa, xf, xK, xmA, xb2s, xP, rp, RPar.f] at hx10 hf5 hpe hAe haA h2e hbK hfK hfa ⊢
    omega
  have hne : xb2s m x + x 10 ≠ xa m x + x 10 := by
    simp only [xe, xa, xf, xK, xmA, xb2s, xP, rp, RPar.f] at hx10 hf5 hpe hAe haA h2e hbK hfK hfa ⊢
    omega
  refine ⟨cfg.E * (xb2s m x + x 10) + x 11, cfg.E * (xa m x + x 10) + x 11, G,
    Rotate.elem_lt h1 hx11, Rotate.elem_lt h2 hx11, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r15, ip_byte]
  · simp only [bkAddr]; rw [r14, ip_byte]

/-- Slot `i < q` of `K`-blocks ends at or before `q·K`. -/
theorem mul_blk {i q K : Nat} (h : i < q) : i * K + K ≤ q * K := by
  have := Nat.mul_le_mul_right K (show i + 1 ≤ q from h)
  rw [Nat.add_mul, Nat.one_mul] at this; exact this

section
variable {m : Machine} {x : Vars}

/-- A drop's numbers: `blockA`'s first block and the `minA` block inside `[bs, bAe)`, the split
below `bs`, `lastA` below `bs`, `buffer2` below the pair. -/
theorem drop_nums {Gp G1 Chr Gr : Nat → Nat → Byte}
    (hok : PairOk cfg.E cfg.key Gp G1 (xP m x))
    (hd : DropPre cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9) (x 7) (x 8))
    (hs : Split cfg.E cfg.key (xP m x) Gr (x 4) (x 5) (x 6) (x 9) (x 10))
    (hm : MinTag cfg.E cfg.key (xP m x) Gr (xbs m x) ((xP m x).n - x 9) (x 11)) :
    xbs m x + xK m x ≤ x 6 ∧ x 11 + xK m x ≤ x 6 ∧ xbs m x ≤ x 11 ∧ x 6 ≤ xe m x ∧
      x 10 ≤ xbs m x ∧ x 9 < xn m x ∧ xn m x ≤ xa m x ∧ xa m x ≤ xla m x ∧
      xla m x + xll m x ≤ xbs m x ∧ (xP m x).b2e ≤ xa m x ∧
      (512 < xll m x → xb2s m x + xll m x ≤ (xP m x).b2e) ∧
      (512 < xK m x → xb2s m x + xK m x ≤ (xP m x).b2e) ∧ 0 < xK m x := by
  obtain ⟨hI, -, hix, -⟩ := hd
  have hix' : x 9 < xn m x := hix
  have hrb : xa m x ≤ xla m x ∧ xla m x + xll m x ≤ xe m x ∧ (xP m x).b2e ≤ xa m x ∧
      (512 < xll m x → xb2s m x + xll m x ≤ (xP m x).b2e) := roll_bounds hI hok
  have hro : 0 < xK m x ∧ x 9 ≤ xn m x ∧ x 5 ≤ x 4 ∧ x 5 ≤ xK m x ∧ xmA m x + x 4 ≤ x 6 ∧
      x 6 ≤ xe m x ∧ xbs m x + (xn m x - x 9) * xK m x = x 6 := hI.1
  have hsp : x 10 ≤ xbs m x := hs.2.1
  obtain ⟨i0, hi0, hmn, -⟩ := hm
  have hi0' : i0 < xn m x - x 9 := hi0
  have hmn' : x 11 = xbs m x + i0 * xK m x := hmn
  have hok' : xn m x ≤ xa m x ∧ (xP m x).b2s ≤ (xP m x).b2e ∧ (xP m x).b2e ≤ xa m x ∧
      ((xP m x).b2s < (xP m x).b2e → xn m x ≤ (xP m x).b2s ∧ xK m x ≤ (xP m x).b2e - (xP m x).b2s) ∧
      (512 < xK m x → (xP m x).b2s < (xP m x).b2e) :=
    ⟨hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.1,
      hok.2.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hq := mul_blk (K := xK m x) hi0'
  have h1 := mul_blk (K := xK m x) (show 0 < xn m x - x 9 by omega)
  rw [Nat.zero_mul, Nat.zero_add] at h1
  have hbs : xla m x + xll m x ≤ xbs m x := Nat.le_add_right _ _
  have hb2 : xb2s m x = (xP m x).b2s := rfl
  refine ⟨by omega, by omega, by omega, hro.2.2.2.2.2.1, hsp, hix', hok'.1, hrb.1, hbs, hrb.2.2.1,
    hrb.2.2.2, fun h => ?_, hro.1⟩
  have := (hok'.2.2.2.1 (hok'.2.2.2.2 h)).2; omega

/-- A roll step's numbers: `blockB = [bAe, min (bAe + K) e)` nonempty, `blockA`'s first block
inside `[bs, bAe)`. -/
theorem step_nums {Gp G1 Chr Gr : Nat → Nat → Byte}
    (hI : RollInv cfg.E cfg.key Gp G1 (xP m x) Chr Gr (x 4) (x 5) (x 6) (x 9))
    (hB : BlkB (xP m x) (x 6) (x 7) (x 8)) (hix : x 9 < (xP m x).n) (h78 : x 7 < x 8) :
    x 7 = x 6 ∧ x 8 ≤ xe m x ∧ xbs m x + xK m x ≤ x 6 ∧ x 6 ≤ xe m x := by
  have hix' : x 9 < xn m x := hix
  have hro : 0 < xK m x ∧ x 9 ≤ xn m x ∧ x 5 ≤ x 4 ∧ x 5 ≤ xK m x ∧ xmA m x + x 4 ≤ x 6 ∧
      x 6 ≤ xe m x ∧ xbs m x + (xn m x - x 9) * xK m x = x 6 := hI.1
  have h1 := mul_blk (K := xK m x) (show 0 < xn m x - x 9 by omega)
  rw [Nat.zero_mul, Nat.zero_add] at h1
  have hB' : (x 7 = x 6 ∧ x 8 = min (x 6 + xK m x) (xe m x)) ∨ (x 7 = x 8 ∧ x 6 = xe m x) := hB
  omega

end

theorem B10553.cut_4580 : CutOK B10553.plan B10553.plan.cuts[398]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .b450a) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, -, hx12, hx13, hne, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, r12, r13, r14, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, hm', hbm, he, -⟩ := drop_nums hok hd hs hm
  have h1 : xbs m x + x 12 < len m := by omega
  have h2 : x 11 + x 12 < len m := by omega
  have hne' : xbs m x + x 12 ≠ x 11 + x 12 := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, cfg.E * (x 11 + x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne', hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r13, r12, ip_byte]
  · simp only [bkAddr]; rw [r14, ip_byte]

theorem B10553.cut_4580_a1 : CutOK B10553.plan B10553.plan.cuts[399]! := by
  cut_intro; intro m mh hA
  refine i3_cut_b1 (ph := .b450b) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, -, hx12, hx13, hx11, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, r12, r13, r14, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, -⟩ := drop_nums hok hd hs hm
  have h1 : xbs m x + x 12 < len m := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, G, Rotate.elem_lt h1 hx13, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r13, r12, ip_byte]
  · rw [r14, hx11, ip_byte]

theorem B10553.cut_45bc : CutOK B10553.plan B10553.plan.cuts[400]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .b48c) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, -, hx13, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, r10, r11, -, -, r20, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, -, hix, hna, hla, hbs, -, -, -, hK⟩ := drop_nums hok hd hs hm
  have h1 : xbs m x < len m := by omega
  have h2 : x 9 < len m := by omega
  have hne : xbs m x ≠ x 9 := by omega
  refine ⟨cfg.E * xbs m x + x 13, cfg.E * x 9 + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r20, r10, ip_byte]
  · simp only [bkAddr]; rw [r11, ip_byte]

theorem B10553.cut_4c38 : CutOK B10553.plan B10553.plan.cuts[436]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bb08) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, G4, -, -, h512, hx12, hx13⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, r12, r13, r14, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, -, -, -, hla, hbs, h2e, -, h2K, -⟩ := drop_nums hok hd hs hm
  have := h2K h512
  have h1 : xbs m x + x 12 < len m := by omega
  have h2 : xb2s m x + x 12 < len m := by omega
  have hne : xbs m x + x 12 ≠ xb2s m x + x 12 := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, cfg.E * (xb2s m x + x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r13, r12, ip_byte]
  · simp only [bkAddr]; rw [r14, ip_byte]

theorem B10553.cut_4c90 : CutOK B10553.plan B10553.plan.cuts[438]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bb60) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, G5, -, -, hx12, hx13⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, r13, r14, r15, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, hsp, -, -, -, -, -, -, -, hK⟩ := drop_nums hok hd hs hm
  have h1 : xbs m x + xK m x - (xbs m x - x 10) + x 12 < len m := by omega
  have h2 : x 10 + x 12 < len m := by omega
  have hne : xbs m x + xK m x - (xbs m x - x 10) + x 12 ≠ x 10 + x 12 := by omega
  refine ⟨cfg.E * (xbs m x + xK m x - (xbs m x - x 10) + x 12) + x 13, cfg.E * (x 10 + x 12) + x 13,
    G, Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r14, r13, ip_byte]
  · simp only [bkAddr]; rw [r15, ip_byte]

theorem B10553.cut_4ddc : CutOK B10553.plan B10553.plan.cuts[442]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bcac) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, -, Gm, -, -, hx12, hY, -, -,
    hx15⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, r11, r12, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, hsp, -⟩ := drop_nums hok hd hs hm
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hY
  have h1 : xla m x + xll m x + x 13 + x 14 < len m := by omega
  have h2 : xla m x + x 12 + x 13 + x 14 < len m := by omega
  have hne : xla m x + xll m x + x 13 + x 14 ≠ xla m x + x 12 + x 13 + x 14 := by omega
  refine ⟨cfg.E * (xla m x + xll m x + x 13 + x 14) + x 15,
    cfg.E * (xla m x + x 12 + x 13 + x 14) + x 15, G,
    Rotate.elem_lt h1 hx15, Rotate.elem_lt h2 hx15, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r12, ip_byte]
  · simp only [bkAddr]; rw [r11, ip_byte]

theorem B10553.cut_4e58 : CutOK B10553.plan B10553.plan.cuts[443]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bd28) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, h512, Gm, -, -, hx12, hY, -, -,
    hx15⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, r10, -, -, -, -, -, -, -, -, r26, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, hsp, -, -, hla, hbs, h2e, h2ll, -⟩ := drop_nums hok hd hs hm
  have := h2ll h512
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hY
  have h1 : xb2s m x + x 12 < len m := by omega
  have h2 : xla m x + x 12 + x 13 < len m := by omega
  have hne : xb2s m x + x 12 ≠ xla m x + x 12 + x 13 := by omega
  refine ⟨cfg.E * (xb2s m x + x 12) + x 15, cfg.E * (xla m x + x 12 + x 13) + x 15, G,
    Rotate.elem_lt h1 hx15, Rotate.elem_lt h2 hx15, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r10, ip_byte]
  · simp only [bkAddr]; rw [r26, ip_byte]

theorem B10553.cut_4f94 : CutOK B10553.plan B10553.plan.cuts[445]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .be64) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, hG, -, hd, hs, hm, h512, Gm, hMA, -, hx13, hx14, -,
    hx15⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, -, -, r16, r17, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨hb, -, -, he, hsp, -, -, hla, hbs, h2e, h2ll, -⟩ := drop_nums hok hd hs hm
  have := h2ll h512
  have hai : x 12 ≤ xll m x := hMA.2.1
  have hYl : (xY m x (xG3 m x Gr)).length = x 10 - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hx13
  have h1 : xla m x + x 12 + x 13 + x 14 < len m := by omega
  have h2 : xb2s m x + x 12 + x 14 < len m := by omega
  have hne : xla m x + x 12 + x 13 + x 14 ≠ xb2s m x + x 12 + x 14 := by omega
  refine ⟨cfg.E * (xla m x + x 12 + x 13 + x 14) + x 15, cfg.E * (xb2s m x + x 12 + x 14) + x 15, G,
    Rotate.elem_lt h1 hx15, Rotate.elem_lt h2 hx15, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r17, ip_byte]
  · simp only [bkAddr]; rw [r16, ip_byte]

theorem B10553.cut_5040 : CutOK B10553.plan B10553.plan.cuts[447]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bf10) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, hI, hB, hix, h78, -, -, -, hx12, hx13, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, -, r15, r16, r17, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨h7, h8, hb, he⟩ := step_nums hI hB hix h78
  have h1 : xbs m x + x 12 < len m := by omega
  have h2 : x 7 - 1 - x 12 < len m := by omega
  have hne : xbs m x + x 12 ≠ x 7 - 1 - x 12 := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, cfg.E * (x 7 - 1 - x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r16, r15, ip_byte]
  · simp only [bkAddr]; rw [r17, r15, ip_byte]

theorem B10553.cut_5094 : CutOK B10553.plan B10553.plan.cuts[449]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bf64) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, hI, hB, hix, h78, -, -, -, hx12, hx13, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨r5, r6, -, -, -, -, -, -, -, -, r17, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨h7, h8, hb, he⟩ := step_nums hI hB hix h78
  have h1 : x 7 + x 12 < len m := by omega
  have h2 : x 8 - 1 - x 12 < len m := by omega
  have hne : x 7 + x 12 ≠ x 8 - 1 - x 12 := by omega
  refine ⟨cfg.E * (x 7 + x 12) + x 13, cfg.E * (x 8 - 1 - x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r5, r17, ip_byte]
  · simp only [bkAddr]; rw [r6, ip_byte]

theorem B10553.cut_50e0 : CutOK B10553.plan B10553.plan.cuts[452]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .bfb0) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, hI, hB, hix, h78, -, -, -, hx12, hx13, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, -, r15, r16, r17, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨h7, h8, hb, he⟩ := step_nums hI hB hix h78
  have h1 : xbs m x + x 12 < len m := by omega
  have h2 : x 8 - 1 - x 12 < len m := by omega
  have hne : xbs m x + x 12 ≠ x 8 - 1 - x 12 := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, cfg.E * (x 8 - 1 - x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r16, r15, ip_byte]
  · simp only [bkAddr]; rw [r17, ip_byte]

theorem B10553.cut_5194 : CutOK B10553.plan B10553.plan.cuts[455]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .c064) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, hI, hB, hix, h78, -, -, hK8, hx12, hx13, -⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, r12, r13, r14, -⟩ := hR
  have hpe : xe m x ≤ len m := (pair_bounds hlv hip.2.2).2.2.1
  obtain ⟨h7, h8, hb, he⟩ := step_nums hI hB hix h78
  have h1 : xbs m x + x 12 < len m := by omega
  have h2 : x 7 + x 12 < len m := by omega
  have hne : xbs m x + x 12 ≠ x 7 + x 12 := by omega
  refine ⟨cfg.E * (xbs m x + x 12) + x 13, cfg.E * (x 7 + x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r13, r12, ip_byte]
  · simp only [bkAddr]; rw [r14, r12, ip_byte]

theorem B10553.cut_54cc : CutOK B10553.plan B10553.plan.cuts[467]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .c39c) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨hpe, hla, hle, -⟩ := fin_bounds hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, -, -, -, Gm, -, -, hx10, hY, -, -, hx13⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, r11, r12, -⟩ := hR
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hY
  have h1 : xla m x + xll m x + x 11 + x 12 < len m := by omega
  have h2 : xla m x + x 10 + x 11 + x 12 < len m := by omega
  have hne : xla m x + xll m x + x 11 + x 12 ≠ xla m x + x 10 + x 11 + x 12 := by omega
  refine ⟨cfg.E * (xla m x + xll m x + x 11 + x 12) + x 13,
    cfg.E * (xla m x + x 10 + x 11 + x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r12, ip_byte]
  · simp only [bkAddr]; rw [r11, ip_byte]

theorem B10553.cut_5560 : CutOK B10553.plan B10553.plan.cuts[468]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .c430) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨hpe, hla, hle, h2e, h2ll⟩ := fin_bounds hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, -, -, h512, Gm, -, -, hx10, hY, -, -, hx13⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, r10, -, -, -, -, -, -, -, r25, -⟩ := hR
  have := h2ll h512
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hY
  have h1 : xb2s m x + x 10 < len m := by omega
  have h2 : xla m x + x 10 + x 11 < len m := by omega
  have hne : xb2s m x + x 10 ≠ xla m x + x 10 + x 11 := by omega
  refine ⟨cfg.E * (xb2s m x + x 10) + x 13, cfg.E * (xla m x + x 10 + x 11) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r10, ip_byte]
  · simp only [bkAddr]; rw [r25, ip_byte]

theorem B10553.cut_5684 : CutOK B10553.plan B10553.plan.cuts[471]! := by
  cut_intro; intro m mh hA
  refine i3_cut_bk (ph := .c554) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun x hpre hcom hlv hip hP hR => ?_) hA
  obtain ⟨hpe, hla, hle, h2e, h2ll⟩ := fin_bounds hlv hip hP
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, -, hG, -, -, -, h512, Gm, hMA, -, hx11, hx12, -, hx13⟩ := hP
  simp only [I3.regs, RegsAre] at hR
  obtain ⟨-, -, -, -, -, -, -, -, r16, r17, -⟩ := hR
  have := h2ll h512
  have hai : x 10 ≤ xll m x := hMA.2.1
  have hYl : (xYf m x Gr).length = xe m x - (xla m x + xll m x) := length_rowsAt _ _ _
  rw [hYl] at hx11
  have h1 : xla m x + x 10 + x 11 + x 12 < len m := by omega
  have h2 : xb2s m x + x 10 + x 12 < len m := by omega
  have hne : xla m x + x 10 + x 11 + x 12 ≠ xb2s m x + x 10 + x 12 := by omega
  refine ⟨cfg.E * (xla m x + x 10 + x 11 + x 12) + x 13, cfg.E * (xb2s m x + x 10 + x 12) + x 13, G,
    Rotate.elem_lt h1 hx13, Rotate.elem_lt h2 hx13, byte_ne hne, hG, ?_, ?_⟩
  · simp only [bkAddr]; rw [r17, ip_byte]
  · simp only [bkAddr]; rw [r16, ip_byte]

end ZesuExec.Fn.SortBlock.C10553
