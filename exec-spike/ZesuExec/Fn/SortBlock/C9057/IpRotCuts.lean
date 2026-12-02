import ZesuExec.Fn.SortBlock.C9057.IpRotForms
import ZesuExec.Fn.SortBlock.C9057.LvElemCuts

/-!
# `sort.block.block__anon_9057`: the cut facts of the rotation's reversal loops (S28, P2)

`B9057+0x3ccc` and `B9057+0x3e80` (`IpRotForms.lean`) start in `SSw`: region 0 the item `F - 1 - t`,
region 1 the item `F - a + t` (`sw_facts`, `x < y` from `2t + 2 ≤ a`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

theorem i5o_cut {pc : Nat} {m mh : Machine} (hA : (i5F pc .ro).A m mh) :
    Env.WF (envSw 15 11 16 23 m mh) (SSw 15 11 16 23) ∧ Match (envSw 15 11 16 23 m mh) (SSw 15 11 16 23) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, -, ⟨Gc, -, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  have hFL : iF m D g s ≤ C10553.lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨-, -, r15, r16, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 15) (rY := 16) hpre hcom hs (x := iF m D g s - a + t)
    (y := iF m D g s - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r15 r16
  exact ⟨wf, mt, hcom.1, hpc⟩

theorem i5t_cut {pc : Nat} {m mh : Machine} (hA : (i5F pc .rt).A m mh) :
    Env.WF (envSw 11 11 10 23 m mh) (SSw 11 11 10 23) ∧ Match (envSw 11 11 10 23 m mh) (SSw 11 11 10 23) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨g, D, s, a, t, hpre, hpc, hcom, hlv, hL, -, ⟨Gc, -, hs⟩, hr⟩ := i5F_iff.mp hA
  obtain ⟨hL5, hsq, ha1, haF, ht⟩ := hL
  have hFL : iF m D g s ≤ C10553.lS m D g := ipFind_le hsq hL5
  have hLn := (C10553.lS_bounds hlv).2
  simp only [P5.regs, RegsAre] at hr
  obtain ⟨r10, r11, -⟩ := hr
  have ⟨wf, mt⟩ := sw_facts (rX := 11) (rY := 10) hpre hcom hs (x := iF m D g s - a + t)
    (y := iF m D g s - 1 - t) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) r11 r10
  exact ⟨wf, mt, hcom.1, hpc⟩

end ZesuExec.Fn.SortBlock.C9057
