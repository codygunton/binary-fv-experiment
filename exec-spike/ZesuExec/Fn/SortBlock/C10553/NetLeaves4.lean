import ZesuExec.Fn.SortBlock.C10553.Plan
import ZesuExec.Fn.SortBlock.C10553.NetLemmas
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_10553`: network-of-4 cut lemmas and leaves (programme plan S28)

First network leaves, the templates for the rest: `leaf_8007720c_1` (a comparator answer
`true` starts swap 0: `cond_lt1`, `netItems_start`) and `leaf_8007720c_0` (answer `false`, the
order bytes known, swap 0 skipped, the call of swap 1: `cond_not_order`, `ord_lt_of_reach`,
`net_call_pre`/`net_call_post`). Registers and frame slots of the target by `regs_of_chk` /
`slots_of_chk` (`C10553/NetCheck.lean`), the checks by `decide`.
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

theorem B10553.cut_8007720c : CutOK B10553.plan B10553.plan.cuts[18]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B10553.cut_80077218 : CutOK B10553.plan B10553.plan.cuts[19]! := by
  cut_intro
  intro m mh hA
  exact cutW_of_net (x := 0) (y := 1) (by decide) (by decide) (by decide) (by decide) hA

theorem B10553.leaf_8007720c_1 : LeafGoal B10553.plan B10553.plan.cuts[18]! (B10553.plan.leaves 0x8007720c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, kb, hpre, hpc, hcom, hlo, hn, hsl, ⟨hi, hj⟩, hr1, hr2⟩ := netF_iff.mp hA
  have hn' : RangeN m k D 4 := hn.resolve_left (by decide)
  simp only [Ph.regs, RegsAre] at hr1
  have hlt := res_ne hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc)
  have hd : mh.reg (Fin.ofNat 32 24) = w (dec m D k) := regsAre_get hr2 (by simp [NT.eval, Ph.j])
  refine ⟨by simp, by dsimp only; unfold bN netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hR := regs_of_chk (fr := 0) (sub := id) (red := redOf 4 0)
    (tgt := [(10, .item 0 0), (9, .ptrc 0), (19, .item 0 0), (20, .item 1 0), (24, .dc), (27, .d104)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have hS := slots_of_chk (fr := 0) (sub := id) (red := redOf 4 0)
    (tgt := [(224, .ptrc 312), (232, .ln), (248, .ptrc 832), (256, .ptrc 728), (264, .dR), (272, .dD), (280, .dS), (288, .ptrc 416), (320, .ptrc 624), (328, .ptrc 520), (400, .numR), (408, .flag), (416, .carry)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])
    (by simp [envF, entryEnv, Env.base]) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · refine netF_iff.mpr ⟨k, D, 0, hpre, he, hst.1, hlo, hn, hS,
      ⟨hj, cond_lt1 hlt, by decide, netItems_start (netItems_keep_mem hst.2 hi)⟩, ?_, hR.2⟩
    rw [phregs_swp (x := 0) (y := 1) (by decide) rfl]; exact ⟨hR.1, trivial⟩
  · have h24 : m'.reg (Fin.ofNat 32 24) = w (dec m D k) := regsAre_get hR (by simp [NT.eval, Ph.j])
    have h20 : m'.reg (Fin.ofNat 32 20) = NT.eval m k D 4 0 (.item 1 0) := regsAre_get hR (by simp [NT.eval, Ph.j])
    have h10 : m'.reg (Fin.ofNat 32 10) = NT.eval m k D 4 0 (.item 0 0) := regsAre_get hR (by simp [NT.eval, Ph.j])
    have hsub := item_sub (a := 0) (b := 1) (o₁ := 0) (o₂ := 0) hpre hlo hn' (by decide) (by decide) (by decide)
    have hdl := dec_le_len hlo
    unfold bS bN netB
    rw [h24, hd, h20, h10]; simp only [NT.eval] at *; rw [hsub]
    simp only [w, BitVec.toNat_ofNat, cfgE] at *
    omega

theorem B10553.leaf_8007720c_0 : LeafGoal B10553.plan B10553.plan.cuts[18]! (B10553.plan.leaves 0x8007720c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, kb, hpre, hpc, hcom, hlo, hn, hsl, ⟨hi, hj⟩, hr1, hr2⟩ := netF_iff.mp hA
  have hn' : RangeN m k D 4 := hn.resolve_left (by decide)
  simp only [Ph.regs, RegsAre] at hr1
  have hlt := res_eq hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc)
  have hcd : Cond m k D 4 0 = false :=
    cond_not_order hlt (Nat.le_of_lt (ord_lt_of_reach (by decide)))
  have hj1 : 0 < (network 4).length := by decide
  have hd : mh.reg (Fin.ofNat 32 24) = w (dec m D k) := regsAre_get hr2 (by simp [NT.eval, Ph.j])
  refine ⟨by simp, by dsimp only; unfold bN netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hR := regs_of_chk (fr := 0) (sub := id) (red := redOf 4 0) (j' := 1)
    (tgt := [(10, .item 3 0), (11, .item 2 0), (1, .c 0x80077e1c), (9, .ptrc 0), (18, .ord 1), (19, .item 0 0), (20, .item 1 0), (21, .item 3 0), (22, .item 2 0), (23, .ord 0), (24, .dc), (27, .d104)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (sub_keep hj1 hcd) redOf_ok hlo (len_lt hpre) (by decide)
  have hS := slots_of_chk (fr := 0) (sub := id) (red := redOf 4 0) (j' := 1)
    (tgt := [(224, .ptrc 312), (232, .ln), (248, .ptrc 832), (256, .ptrc 728), (264, .dR), (272, .dD), (280, .dS), (288, .ptrc 416), (320, .ptrc 624), (328, .ptrc 520), (400, .numR), (408, .flag), (416, .carry)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])
    (by simp [envF, entryEnv, Env.base]) (sub_keep hj1 hcd) redOf_ok hlo (len_lt hpre) (by decide)
  have hi' := netItems_skip hj1 hcd (netItems_keep_mem hst.2 hi)
  obtain ⟨h10, h11, h1, hR'⟩ := hR
  simp only [NT.eval] at h10 h11 h1
  replace h1 : m'.reg 1 = w 0x80077e1c := h1
  replace h10 : m'.reg 10 = _ := h10
  replace h11 : m'.reg 11 = _ := h11
  exit_intro
  all_goals dsimp only
  · exact he
  · exact net_call_pre hpre hst.1 hlo hn' hi' (x := 2) (y := 3) (by decide) (by decide) (by decide)
      h10 h11 (by unfold RetAligned; rw [h1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := net_call_post hpre hst.1 hlo hn' hi' (x := 2) (y := 3) (by decide) (by decide) h10 h11 hpost
  · rw [hq.2.2.2.1, h1]; decide
  · refine netF_iff.mpr ⟨k, D, 0, hpre, by rw [hq.2.2.2.1, h1]; decide, hq.1, hlo, hn,
      slots_call hpre hst.1 hpost hS (by decide), ⟨hq.2.1, by decide⟩, ⟨hq.2.2.1, trivial⟩,
      regsAre_call hq.2.2.2.2 (by decide) hR'⟩
  · have h24 : m''.reg (Fin.ofNat 32 24) = w (dec m D k) :=
      (hq.2.2.2.2 24 (by decide)).trans (regsAre_get hR' (by simp [NT.eval]))
    unfold bN netB; rw [h24, hd]; simp only [ltC, BaLessThan.bound]; omega

end ZesuExec.Fn.SortBlock.C10553
