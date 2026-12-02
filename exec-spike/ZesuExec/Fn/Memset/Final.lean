import ZesuExec.Fn.Memset.Proof
import ZesuExec.Image.All
import ZesuExec.Platform

/-!
# `memset` at the global image (programme plan S38.5)

`memset_spec`, the end theorem at `zesuImage` under its name and statement: `memset_spec_of` at
`zesuImage` (`image_sub`, `Image/All.lean`). The non-vacuity witness of `Pre`.
-/

namespace ZesuExec.Fn.Memset
open ZesuExec

theorem memset_spec : Spec zesuImage entry bound Pre Post := memset_spec_of zesuImage image_sub

/-- `memset(ramAddr+0x100000, 0x5a, 16)` with the 16 bytes present. -/
def nvMachine : Machine where
  regs := fun i => if i.val = 1 then plat% romAddr else if i.val = 10 then plat% ramAddr + 0x100000
    else if i.val = 11 then 0x5a else if i.val = 12 then 16 else 0
  pc := BitVec.ofNat 64 entry
  mem := fun x => if plat% ramAddr + 0x100000 ≤ x.toNat ∧ x.toNat < plat% ramAddr + 0x100010 then some 0 else none

theorem pre_nonvacuous : ∃ m : Machine, m.pc.toNat = entry ∧ Pre m :=
  ⟨nvMachine, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩

end ZesuExec.Fn.Memset
