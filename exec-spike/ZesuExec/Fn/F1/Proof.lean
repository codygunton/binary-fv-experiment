import ZesuExec.Fn.F1.Vc
import ZesuExec.Fn.F1.Auto

/-!
# F1 proof: `f1_spec : Spec zesuImage F1+0x0 197 (Pre Alloc.contract L items) (Post …)`

From `F1.reach` (`zesu_assemblew F1` here: the items of `Fn/F1/Vc.lean` and the generated
`Auto<k>.lean`) at the entry cut, whose assertion is `Pre` of the entry
machine and whose budget is `bound`; generic in the allocator contract (`f1_spec_keep`, which TX
and DTF call), closed with the proved instance `Alloc.contract` (`f1_spec`).
-/

namespace ZesuExec.Fn.F1
open ZesuExec ZesuExec.Vc

zesu_assemblew F1

/-- F1 meets its contract with the stronger exit `PostKeep` (the items unchanged when the list
does not grow), for any allocator meeting `AllocContract`. -/
theorem f1_spec_keep (A : AllocContract zesuImage) (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre A L items) (PostKeep A L items) :=
  fun m hpc hpre => F1.reach cE (by simp [F1.plan, vcPlan]) ⟨A, L, items, m⟩ m ⟨rfl, hpc, hpre⟩

/-- F1 meets its contract over the proved allocator. -/
theorem f1_spec (L : List (Word × Nat)) (items : List Byte) :
    Spec zesuImage entry bound (Pre Alloc.contract L items) (Post Alloc.contract L items) :=
  fun m hpc hpre => (f1_spec_keep Alloc.contract L items m hpc hpre).mono (Nat.le_refl _)
    fun _ h => h.1

/--
info: 'ZesuExec.Fn.F1.f1_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f1_spec

end ZesuExec.Fn.F1
