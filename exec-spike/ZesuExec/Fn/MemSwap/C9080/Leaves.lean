import ZesuExec.Fn.MemSwap.C9080.Lemmas
import ZesuExec.Vc.Tactics
import ZesuExec.Image.Names

/-!
# `mem.swap__anon_9080`: cut lemmas and leaves

The two entry cuts (`cE`, `cQ` alt 1) and their one leaf each, the return: `E_post`/`Q_post`
with the write list checked by `decide` (`swapB`, `sameB`).
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine

theorem Swap9080.cut_0 : CutOK Swap9080.plan Swap9080.plan.cuts[0]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre, hd⟩ := hA
  exact ⟨(cutE_facts hpre hd).1, (cutE_facts hpre hd).2, hpre.1, hpc⟩

theorem Swap9080.cut_0_a1 : CutOK Swap9080.plan Swap9080.plan.cuts[1]! := by
  cut_intro; intro m mh hA; obtain ⟨rfl, hpc, hpre, he⟩ := hA
  exact ⟨(cutQ_facts hpre he).1, (cutQ_facts hpre he).2, hpre.1, hpc⟩

theorem ret_al {m : Machine} (h : Pre m) :
    ((m.reg 1 &&& BitVec.ofNat 64 18446744073709551614).toNat % 4 = 0) := h.2.2.1

theorem Swap9080.leaf_0_0 :
    LeafGoal Swap9080.plan Swap9080.plan.cuts[0]! (Swap9080.plan.leaves addr% Swap9080)[0]! := by
  leaf_intro
  intro m mh hA _
  obtain ⟨rfl, -, hpre, -⟩ := hA
  refine ⟨?_, by simp [bound], fun m' hm' he hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, env0, entryEnv]
    exact ret_al hpre
  dsimp only at hm' he hso; simp only [ExitOk] at he
  exact E_post hpre hm' hso he (by decide) (by decide) (by decide) (by decide)

theorem Swap9080.leaf_0_a1_0 :
    LeafGoal Swap9080.plan Swap9080.plan.cuts[1]! (Swap9080.plan.leavesAlt addr% Swap9080 1)[0]! := by
  leaf_intro
  intro m mh hA _
  obtain ⟨rfl, -, hpre, he⟩ := hA
  refine ⟨?_, by simp [bound], fun m' hm' hx hso => ?_⟩
  · intro o ho; simp at ho; subst ho
    simp [Oblig.holds, Sym.eval, BinOp.eval, envQ, entryEnv]
    exact ret_al hpre
  dsimp only at hm' hx hso; simp only [ExitOk] at hx
  exact Q_post hpre he hm' hso hx (by decide) (by decide) (by decide) (by decide)

end ZesuExec.Fn.MemSwap.C9080
