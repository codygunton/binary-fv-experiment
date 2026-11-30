import ZesuExec.Fn.SortBlock.C9057.IpS1Forms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts
import ZesuExec.Fn.SortBlock.C9057.Ip2Lib

/-!
# `sort.block.block__anon_9057`: the cut facts of the pair body's reversal loops (S33 segment 1)

`B9057+0x4bc8`, `B9057+0x4d88`, `B9057+0x4f34` (`IpS1Forms.lean`) start in `SSw`: region 0 the
item the decreasing pointer addresses, region 1 the one of the increasing pointer (`sw_facts`,
`x < y` from `2t + 2 ≤` the reversed run's length).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe)

/-- The pair's bounds: `A.start < A.end < B.end ≤ len`. -/
theorem ip9_bounds {m : Machine} {g D s j : Nat} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (hip : IpOk9 m g D s j) :
    ia m D g s j < pb m D g j ∧ pb m D g j < pe m D g j ∧ pe m D g j ≤ len m ∧ len m < 2 ^ 28 := by
  have hl28 := lvLen hpre
  obtain ⟨hab, hbe, hel, -⟩ := C10553.pair_bounds hlv hip.2.2
  obtain ⟨h21, hB2, h2B, hFdef, hBF, hFL, hLn, -, hss⟩ := i2_sizes hpre hlv hip.1 hip.2.1
  have hd := div_sqrt_le hip.2.1 (by omega)
  have hFlt : iF m D g s < lS m D g := by
    have hmul : 22 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    have hsq1 := hip.2.1.1
    have hBdef : iB m D g s = lS m D g / s + 1 := rfl
    rw [hFdef]; split <;> omega
  refine ⟨?_, by omega, hel, hl28⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : pb m D g 0 = lS m D g := C10553.lv_one
    rw [show ia m D g s 0 = iF m D g s from if_pos rfl]; omega
  · rw [show ia m D g s j = pa m D g j from if_neg (show j ≠ 0 by omega)]; omega

theorem s1rA_cut {pc : Nat} {m mh : Machine} (hA : (ip9BF pc .rA).A m mh) :
    Env.WF (envSw 12 12 10 11 m mh) (SSw 12 12 10 11) ∧ Match (envSw 12 12 10 11 m mh) (SSw 12 12 10 11) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, -, ⟨G1, Gc, -, -, hs, -⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨r10, -, r12, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 12) (rY := 10) hpre hcom hs (x := ia m D g s j + t)
    (y := pb m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r12 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem s1rB_cut {pc : Nat} {m mh : Machine} (hA : (ip9BF pc .rB).A m mh) :
    Env.WF (envSw 11 12 12 11 m mh) (SSw 11 12 12 11) ∧ Match (envSw 11 12 12 11 m mh) (SSw 11 12 12 11) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, -, ⟨G1, Gc, -, -, hs, -⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, r11, r12, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 11) (rY := 12) hpre hcom hs (x := pb m D g j + t)
    (y := pe m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r11 r12
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem s1rC_cut {pc : Nat} {m mh : Machine} (hA : (ip9BF pc .rC).A m mh) :
    Env.WF (envSw 18 12 10 11 m mh) (SSw 18 12 10 11) ∧ Match (envSw 18 12 10 11 m mh) (SSw 18 12 10 11) mh ∧
      RodataLoaded zesuImage mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, j, s, t, hpre, hpc, hcom, hlv, ⟨hip, ht⟩, -, ⟨G1, Gc, -, -, hs, -⟩, hr⟩ := ip9BF_iff.mp hA
  obtain ⟨h1, h2, h3, h4⟩ := ip9_bounds hpre hlv hip
  simp only [Ip9B.regs, RegsAre] at hr
  obtain ⟨-, r10, -, r18, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 18) (rY := 10) hpre hcom hs (x := ia m D g s j + t)
    (y := pe m D g j - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r18 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
