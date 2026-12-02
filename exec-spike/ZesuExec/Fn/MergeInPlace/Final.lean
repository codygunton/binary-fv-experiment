import ZesuExec.Fn.MergeInPlace.Spec
import ZesuExec.Fn.Common

/-!
# `sort.block.mergeInPlace` copies at the global image (programme plan S38.5)

`Pre`, the precondition of the copies' end theorems at `zesuImage` (`PreAt c zesuImage`, written
out: the statements keep their form since S16).
-/

namespace ZesuExec.Fn.MergeInPlace
open ZesuExec ZesuExec.Sym ZesuExec.Fn.Rotate

/-- The register indices `11`, `12` as `Spec.lean` elaborates them (the `NeZero 32` instance
argument is `Spec.lean`'s auxiliary proof `ptr._proof_1`), so that `Pre` is the same term as
before S38.5 and its statement hash is unchanged. -/
local notation "r11" =>
  (@OfNat.ofNat (Fin 32) (nat_lit 11) (@Fin.instOfNat 32 ZesuExec.Fn.MergeInPlace.ptr._proof_1 (nat_lit 11)))
local notation "r12" =>
  (@OfNat.ofNat (Fin 32) (nat_lit 12) (@Fin.instOfNat 32 ZesuExec.Fn.MergeInPlace.ptr._proof_1 (nat_lit 12)))

section
variable (c : Cfg)

def Pre (m : Machine) : Prop :=
  RodataLoaded zesuImage m ∧ StackOk m c.fs ∧ RetAligned m ∧
  Machine.readable (m.reg r11).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg r11 + BitVec.ofNat 64 j)).isSome) ∧
  Machine.readable (m.reg r12).toNat 16 = true ∧ (∀ j < 16, (m.mem (m.reg r12 + BitVec.ofNat 64 j)).isSome) ∧
  aS m ≤ aE m ∧ aE m = bS m ∧ bS m ≤ bE m ∧
  Machine.writable (ptr m).toNat (32 * bE m) = true ∧
  (∀ j < 32 * bE m, (m.mem (ptr m + BitVec.ofNat 64 j)).isSome) ∧
  Disjoint (ptr m, 32 * bE m) (frame c m, c.fs) ∧
  Disjoint (m.reg r11, 16) (m.reg r12, 16) ∧ Disjoint (m.reg r11, 16) (frame c m, c.fs) ∧
  Disjoint (m.reg r12, 16) (frame c m, c.fs) ∧
  Sorted (c.key m) (win (items m (ptr m)) (aS m) (aE m)) ∧
  Sorted (c.key m) (win (items m (ptr m)) (bS m) (bE m)) ∧ c.pre m

end

theorem pre_iff {c : Cfg} {m : Machine} : Pre c m ↔ PreAt c zesuImage m := Iff.rfl

end ZesuExec.Fn.MergeInPlace
