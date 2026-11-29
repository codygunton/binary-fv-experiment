import ZesuExec.Fn.SortBlock.C9057.Runs
import ZesuExec.Fn.AeLessThan.Proof
import ZesuExec.Fn.MemSwap.C9080.Proof
import ZesuExec.Fn.Memset.Proof
import ZesuExec.Fn.Preserve
import ZesuExec.Vc.Assemble

/-!
# `sort.block.block__anon_9057`: its callees in the obligation framework

The callees of `__anon_9057` by the return address of their call sites (from the disassembly;
`Plan.callee`): the comparator `buildAccessedEntries…lt` (`AeLessThan.ae_spec`), `mem.swap__anon_9080`
(`MemSwap.C9080.swap9080_spec`, also the tail callee at its entry `0x80074838`), `memcpy` (the
service, `Callee.memcpy`), `memset` (`Memset.memset_spec`) and `mergeInPlace__anon_9098` (the
in-place branch's two calls; its callee is added with `m9098_spec`). Each spec is wrapped with
`Fn.Preserved` (as `ltC` of `C10553/Vc.lean`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- `buildAccessedEntries…lt` (`AeLessThan.ae_spec`), with `Preserved`. -/
def ltC : Callee Machine zesuImage where
  entry := AeLessThan.entry
  bound := AeLessThan.bound
  Pre _ _ m := AeLessThan.Pre m
  Post _ _ m m' := AeLessThan.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (AeLessThan.ae_spec m hpc hpre)

/-- `mem.swap__anon_9080` (`MemSwap.C9080.swap9080_spec`), with `Preserved`. -/
def swapC : Callee Machine zesuImage where
  entry := MemSwap.C9080.entry
  bound := MemSwap.C9080.bound
  Pre _ _ m := MemSwap.C9080.Pre m
  Post _ _ m m' := MemSwap.C9080.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (MemSwap.C9080.swap9080_spec m hpc hpre)

/-- `memset` (`Memset.memset_spec`). -/
def memsetC : Callee Machine zesuImage where
  entry := Fn.Memset.entry
  bound := Fn.Memset.bound
  Pre _ _ := Fn.Memset.Pre
  Post _ _ := Fn.Memset.Post
  spec _ _ := Fn.Memset.memset_spec

/-- The comparator calls' return addresses (150). -/
def ltRets : List Nat := [
  0x8006b8d8, 0x8006b904, 0x8006b930, 0x8006bb20, 0x8006bb58, 0x8006bba0, 0x8006bbdc, 0x8006bc14,
  0x8006bc74, 0x8006bcd0, 0x8006bd5c, 0x8006bd98, 0x8006bdec, 0x8006be20, 0x8006be6c, 0x8006bea8,
  0x8006bf00, 0x8006bf34, 0x8006bf68, 0x8006bfa8, 0x8006bfe0, 0x8006c01c, 0x8006c048, 0x8006c0a8,
  0x8006c104, 0x8006c148, 0x8006c168, 0x8006c184, 0x8006c1b0, 0x8006c1e8, 0x8006c220, 0x8006c2a0,
  0x8006c2d0, 0x8006c2f4, 0x8006c330, 0x8006c360, 0x8006c384, 0x8006c3bc, 0x8006c3f0, 0x8006c41c,
  0x8006c450, 0x8006c4b4, 0x8006c4e4, 0x8006c520, 0x8006c55c, 0x8006c588, 0x8006c5b4, 0x8006c5fc,
  0x8006c62c, 0x8006c64c, 0x8006c668, 0x8006c6b0, 0x8006c6d8, 0x8006c700, 0x8006c738, 0x8006c778,
  0x8006c7c4, 0x8006c7f0, 0x8006c82c, 0x8006c864, 0x8006c8b8, 0x8006c8d0, 0x8006c930, 0x8006c948,
  0x8006c988, 0x8006c9a0, 0x8006c9e0, 0x8006c9f8, 0x8006ca20, 0x8006ca4c, 0x8006ca68, 0x8006ca88,
  0x8006cab8, 0x8006caf8, 0x8006cb10, 0x8006cb5c, 0x8006cb88, 0x8006cbd4, 0x8006cbec, 0x8006cc2c,
  0x8006cc44, 0x8006cc70, 0x8006cc94, 0x8006ccc0, 0x8006cd14, 0x8006cd48, 0x8006cd7c, 0x8006cda8,
  0x8006cdf4, 0x8006ce20, 0x8006ce74, 0x8006ce8c, 0x8006cee0, 0x8006cef8, 0x8006cf38, 0x8006cf50,
  0x8006cf9c, 0x8006cfb4, 0x8006cfe4, 0x8006d024, 0x8006d05c, 0x8006d084, 0x8006d0a0, 0x8006d0cc,
  0x8006d118, 0x8006d130, 0x8006d154, 0x8006d460, 0x8006d52c, 0x8006d5e4, 0x8006d66c, 0x8006d6a8,
  0x8006d7cc, 0x8006d888, 0x8006d9a0, 0x8006db48, 0x8006db7c, 0x8006dc3c, 0x8006df18, 0x8006df6c,
  0x8006dfd0, 0x8006e1fc, 0x8006e24c, 0x8006e2ac, 0x8006e61c, 0x8006eb6c, 0x8006ec2c, 0x8006ef6c,
  0x8006efac, 0x8006f004, 0x8006f994, 0x8006f9e0, 0x8006fa34, 0x80070390, 0x800708f8, 0x80070ebc,
  0x80070f48, 0x8007133c, 0x800713dc, 0x80071ea0, 0x80072c80, 0x80072ddc, 0x80073074, 0x800732c8,
  0x8007331c, 0x80073380, 0x80073a30, 0x80073a74, 0x80073ac8, 0x800740c8]

/-- The `mem.swap` calls' return addresses (61; the tail call at `0x8007411c` is `Plan.tail`). -/
def swapRets : List Nat := [
  0x8006b8f0, 0x8006b920, 0x8006ba64, 0x8006bb38, 0x8006bb70, 0x8006bbb8, 0x8006bbf4, 0x8006bc38,
  0x8006bc8c, 0x8006bd00, 0x8006bd74, 0x8006be04, 0x8006be44, 0x8006bf18, 0x8006bf4c, 0x8006bf8c,
  0x8006c060, 0x8006c0c0, 0x8006c11c, 0x8006c1cc, 0x8006c244, 0x8006c2b8, 0x8006c39c, 0x8006c3d4,
  0x8006c408, 0x8006c480, 0x8006c4cc, 0x8006c538, 0x8006c574, 0x8006c5a0, 0x8006c614, 0x8006c68c,
  0x8006c71c, 0x8006c750, 0x8006c790, 0x8006c7dc, 0x8006c844, 0x8006c888, 0x8006c900, 0x8006c96c,
  0x8006c9c4, 0x8006caa4, 0x8006cad0, 0x8006cb28, 0x8006cb40, 0x8006cbb8, 0x8006cc10, 0x8006cce4,
  0x8006cd60, 0x8006cd94, 0x8006ce0c, 0x8006ce44, 0x8006ceb0, 0x8006cf1c, 0x8006cf80, 0x8006d008,
  0x8006d03c, 0x8006d0b8, 0x8006d0fc, 0x80072df4, 0x80072e1c]

/-- The `memcpy` calls' return addresses (20). -/
def cpyRets : List Nat := [
  0x8006d2f0, 0x8006d310, 0x8006d4c8, 0x8006d4f0, 0x8006d6f0, 0x8006d728, 0x8006d758, 0x8006d824,
  0x8006d844, 0x8006da6c, 0x8006da8c, 0x8006dad4, 0x8006dcc4, 0x8006dd08, 0x8006e510, 0x8006eba8,
  0x80070208, 0x80070b38, 0x800714c8, 0x8007151c]

/-- The `memset` call's return address. -/
def setRets : List Nat := [
  0x8006ddb0]

/-- The `mergeInPlace__anon_9098` calls' return addresses (in-place branch). -/
def mipRets : List Nat := [
  0x80071444, 0x80072d14]

/-- The callee of the call returning to `r` (`mergeInPlace__anon_9098` is added with its spec). -/
def calleeAt (r : Nat) : Option (Callee Machine zesuImage) :=
  if r ∈ ltRets then some ltC else if r ∈ swapRets then some swapC
  else if r ∈ cpyRets then some (Callee.memcpy _ _) else if r ∈ setRets then some memsetC
  else none

/-- The tail callee at `pc`: `mem.swap` (the short arms' final `swap(0, 1)`). -/
def tailAt (pc : Nat) : Option (Callee Machine zesuImage) :=
  if pc = MemSwap.C9080.entry then some swapC else none

end ZesuExec.Fn.SortBlock.C9057
