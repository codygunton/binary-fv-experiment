import ZesuExec.Fn.SortBlock.C10553.Ip4Lib
import ZesuExec.Fn.SortBlock.IpRollDrop

/-!
# `sort.block.block__anon_10553`: the pair loop's final merge, leaves (programme plan S28, P3)

The final merge of a pair (`blockA` empty: `lastA` with the rest of `B`), `mergeExternal` through
the cache (`lastA ≤ 512`: `0x8007c0e4 … 0x8007c280`) or `mergeInternal` with `buffer2`
(`0x8007c2f0 … 0x8007c554`), and back to the pair loop's `done`/`rdone` (`roll_fin`,
`ippair_step`). Plan indices 456–471.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy SlotsAre FrameU64 Inv MergeOf Sorted)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Facts of the final merge -/

/-- The bounds of a rolling state: `a ≤ la`, `la + ll ≤ e`, `buffer2` below `a`, and `buffer2`
holds `lastA` when `ll > 512`. -/
theorem P3E.roll_bounds {E : Nat} {key : List Byte → List Byte} {Gp G1 Ch G : Nat → Nat → Byte}
    {P : RPar} {lr lbl bAe ix : Nat} (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (hok : PairOk E key Gp G1 P) :
    P.a ≤ P.la lr bAe ix ∧ P.la lr bAe ix + P.ll ix ≤ P.e ∧ P.b2e ≤ P.a ∧
      (512 < P.ll ix → P.b2s + P.ll ix ≤ P.b2e) := by
  obtain ⟨⟨hK, -, -, -, hlr, hbe, hpos⟩, -, ⟨-, hL⟩, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2e, -⟩ := hok
  refine ⟨?_, ?_, h2e, fun h5 => ?_⟩
  · simp only [RPar.la]; omega
  · simp only [RPar.bs] at hpos; omega
  · have := (hL h5).2.1; omega

section
variable {m mh : Machine} {x : Vars}

/-- The pair's bounds inside the final merge. -/
theorem P3E.fin_bounds {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (h : XFin m mh x F) :
    xe m x ≤ len m ∧ xa m x ≤ xla m x ∧ xla m x + xll m x ≤ xe m x ∧ (xP m x).b2e ≤ xa m x ∧
      (512 < xll m x → xb2s m x + xll m x ≤ (xP m x).b2e) := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, hI, -, -⟩ := h
  exact ⟨(pair_bounds hlv hip.2.2).2.2.1, P3E.roll_bounds hI hok⟩

end

/-! ## Cut lemmas of the byte loops -/

theorem P3E.ip_byte (m : Machine) (e k : Nat) : ip m e + w k = ptr m + w (cfg.E * e + k) := by
  rw [ip, add_w_add, cfgE]

/-- `i3_cut_bk` with the level's facts available to the byte addresses. -/
theorem P3E.cut_bk {ph : I3} {m mh : Machine} {r0 r1 : Nat} {k0 k1 : Option Nat}
    (hS : ph.S = SBK cfg r0 k0 r1 k1) (hE : ph.env m mh = envBK cfg r0 k0 r1 k1 m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8)
    (h12 : r1 ≠ 2) (h18 : r1 ≠ 8)
    (hbytes : ∀ x : Vars, Pre cfg m → LvOk m (x 0) (x 1) → IpOk m (x 0) (x 1) (x 3) (x 2) →
      ph.P m mh x → RegsAre mh (ph.regs m x) →
      ∃ qx qy G, qx < cfg.E * len m ∧ qy < cfg.E * len m ∧ qx ≠ qy ∧
        SliceIs cfg.E (len m) (ptr m) mh G ∧
        bkAddr mh r0 k0 = ptr m + w qx ∧ bkAddr mh r1 k1 = ptr m + w qy)
    (hA : (i3F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hR⟩ := i3F_A hA
  obtain ⟨qx, qy, G, hx, hy, hxy, hs, hbx, hby⟩ := hbytes x hpre hlv hip hP hR
  rw [hS, hE]
  have := cutBK_facts hpre hcom h0 h1 h01 h02 h08 h12 h18 hx hy hxy hs hbx hby
  exact ⟨this.1, this.2, hcom.1, hpc⟩

theorem P3E.elem_lt' {e k : Nat} (he : e < len m) (hk : k < cfg.E) : cfg.E * e + k < cfg.E * len m := by
  have := Nat.mul_le_mul_left cfg.E he; rw [Nat.mul_succ] at this; omega

end ZesuExec.Fn.SortBlock.C10553
