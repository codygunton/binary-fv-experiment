import ZesuExec.Fn.AeLessThan.Snaps
import ZesuExec.Fn.AeLessThan.LeavesB
import ZesuExec.Fn.AeLessThan.LeavesC

/-!
# `buildAccessedEntries…lt` over its own image: `ae_spec_of`

`Ae.reach` (`zesu_assemble Ae`; the plan is over `image`) at the entry cut, whose assertion is
`PreAt image` of the entry machine and whose budget is `bound`; then `Spec.of_sub` to any image
that contains `image` (programme plan S38.4). `Final.lean` states it at `zesuImage`.
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Vc ZesuExec.Sym

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`), so the kernel
compares each run equation's arguments instead of re-evaluating every run in `F.reach_from`. -/
theorem Ae.run_0 : run image cutPcs 400 entry S0 = some runE_leaves := runE
theorem Ae.run_158 : run image cutPcs 400 (pcB 2) SF = some runB2_leaves := runB2
theorem Ae.run_178 : run image cutPcs 400 (pcB 3) SF = some runB3_leaves := runB3
theorem Ae.run_194 : run image cutPcs 400 (pcB 4) SF = some runB4_leaves := runB4
theorem Ae.run_1b0 : run image cutPcs 400 (pcB 5) SF = some runB5_leaves := runB5
theorem Ae.run_1cc : run image cutPcs 400 (pcB 6) SF = some runB6_leaves := runB6
theorem Ae.run_1e8 : run image cutPcs 400 (pcB 7) SF = some runB7_leaves := runB7
theorem Ae.run_204 : run image cutPcs 400 (pcB 8) SF = some runB8_leaves := runB8
theorem Ae.run_220 : run image cutPcs 400 (pcB 9) SF = some runB9_leaves := runB9
theorem Ae.run_23c : run image cutPcs 400 (pcB 10) SF = some runB10_leaves := runB10
theorem Ae.run_258 : run image cutPcs 400 (pcB 11) SF = some runB11_leaves := runB11
theorem Ae.run_274 : run image cutPcs 400 (pcB 12) SF = some runB12_leaves := runB12
theorem Ae.run_290 : run image cutPcs 400 (pcB 13) SF = some runB13_leaves := runB13
theorem Ae.run_2b4 : run image cutPcs 400 (pcB 14) SF = some runB14_leaves := runB14
theorem Ae.run_2e0 : run image cutPcs 400 (pcB 15) SF = some runB15_leaves := runB15
theorem Ae.run_30c : run image cutPcs 400 (pcB 16) SF = some runB16_leaves := runB16
theorem Ae.run_338 : run image cutPcs 400 (pcB 17) SF = some runB17_leaves := runB17
theorem Ae.run_364 : run image cutPcs 400 (pcB 18) SF = some runB18_leaves := runB18
theorem Ae.run_390 : run image cutPcs 400 (pcB 19) SF = some runB19_leaves := runB19
theorem Ae.run_3a0 : run image cutPcs 400 epi SE = some runEp_leaves := runEp

zesu_assemble Ae

theorem ae_spec_image : Spec image entry bound (PreAt image) Post :=
  fun m hpc hpre => Ae.reach cE (by simp [Ae.plan, vcPlan]) m m ⟨rfl, hpc, hpre⟩

theorem ae_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  Spec.of_sub h ae_spec_image fun _ hp => ⟨hp.1.of_sub h, hp.2⟩

/-- Contract rule (b): `Post` holds on the Unicorn snapshots `test/snapshots/A4980` (the inputs
of `L5392`: all bytes equal, the first difference at bytes 0–19 both ways, unsigned bytes, `b`
before `a` in memory), evaluated by `decide`. -/
theorem post_snapshot : snaps.all SnapOk = true := by decide +kernel

end ZesuExec.Fn.AeLessThan
