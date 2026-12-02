import ZesuExec.Fn.SortBlock.C9057.Runs
import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Fn.MemSwap.C9080.Spec
import ZesuExec.Fn.Memset.Spec
import ZesuExec.Fn.Preserve
import ZesuExec.Vc.Assemble

/-!
# `sort.block.block__anon_9057`: its callees in the obligation framework

The callees of `__anon_9057` by the return address of their call sites (from the disassembly;
`Plan.callee`): the comparator `buildAccessedEntries…lt` (`Fn/AeLessThan`), `mem.swap__anon_9080`
(`Fn/MemSwap/C9080`, also the tail callee at its entry `Swap9080+0x0`), `memcpy` (the
service, `Callee.memcpy`), `memset` (`Fn/Memset`) and `mergeInPlace__anon_9098` (the
in-place branch's two calls; its callee is added with its contract). Each is over `imageC`, called
with its precondition and the callees' contracts `Ctx` (`Fn/SortBlock/Ctx.lean`), and the spec is
the contract in `Ctx`, wrapped with `Fn.Preserved` (as `ltC` of `C10553/Vc.lean`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc

/-- `buildAccessedEntries…lt` over `imageC` (its contract from `Ctx`), with `Preserved`. -/
def ltC : Callee Machine imageC where
  entry := AeLessThan.entry
  bound := AeLessThan.bound
  Pre _ _ m := AeLessThan.PreAt imageC m ∧ Ctx
  Post _ _ m m' := AeLessThan.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (hpre.2.ae m hpc hpre.1)

/-- `mem.swap__anon_9080` over `imageC` (its contract from `Ctx`), with `Preserved`. -/
def swapC : Callee Machine imageC where
  entry := MemSwap.C9080.entry
  bound := MemSwap.C9080.bound
  Pre _ _ m := MemSwap.C9080.PreAt imageC m ∧ Ctx
  Post _ _ m m' := MemSwap.C9080.Post m m' ∧ Fn.Preserved m m'
  spec _ _ := fun m hpc hpre => Fn.Reaches.preserve (hpre.2.swap m hpc hpre.1)

/-- `memset` over `imageC` (its contract from `Ctx`). -/
def memsetC : Callee Machine imageC where
  entry := Fn.Memset.entry
  bound := Fn.Memset.bound
  Pre _ _ m := Fn.Memset.Pre m ∧ Ctx
  Post _ _ := Fn.Memset.Post
  spec _ _ := fun m hpc hpre => hpre.2.ms m hpc hpre.1

/-- The comparator calls' return addresses (150). -/
def ltRets : List Nat := [
  addr% B9057 + 0x80, addr% B9057 + 0xac, addr% B9057 + 0xd8, addr% B9057 + 0x2c8, addr% B9057 + 0x300, addr% B9057 + 0x348, addr% B9057 + 0x384, addr% B9057 + 0x3bc,
  addr% B9057 + 0x41c, addr% B9057 + 0x478, addr% B9057 + 0x504, addr% B9057 + 0x540, addr% B9057 + 0x594, addr% B9057 + 0x5c8, addr% B9057 + 0x614, addr% B9057 + 0x650,
  addr% B9057 + 0x6a8, addr% B9057 + 0x6dc, addr% B9057 + 0x710, addr% B9057 + 0x750, addr% B9057 + 0x788, addr% B9057 + 0x7c4, addr% B9057 + 0x7f0, addr% B9057 + 0x850,
  addr% B9057 + 0x8ac, addr% B9057 + 0x8f0, addr% B9057 + 0x910, addr% B9057 + 0x92c, addr% B9057 + 0x958, addr% B9057 + 0x990, addr% B9057 + 0x9c8, addr% B9057 + 0xa48,
  addr% B9057 + 0xa78, addr% B9057 + 0xa9c, addr% B9057 + 0xad8, addr% B9057 + 0xb08, addr% B9057 + 0xb2c, addr% B9057 + 0xb64, addr% B9057 + 0xb98, addr% B9057 + 0xbc4,
  addr% B9057 + 0xbf8, addr% B9057 + 0xc5c, addr% B9057 + 0xc8c, addr% B9057 + 0xcc8, addr% B9057 + 0xd04, addr% B9057 + 0xd30, addr% B9057 + 0xd5c, addr% B9057 + 0xda4,
  addr% B9057 + 0xdd4, addr% B9057 + 0xdf4, addr% B9057 + 0xe10, addr% B9057 + 0xe58, addr% B9057 + 0xe80, addr% B9057 + 0xea8, addr% B9057 + 0xee0, addr% B9057 + 0xf20,
  addr% B9057 + 0xf6c, addr% B9057 + 0xf98, addr% B9057 + 0xfd4, addr% B9057 + 0x100c, addr% B9057 + 0x1060, addr% B9057 + 0x1078, addr% B9057 + 0x10d8, addr% B9057 + 0x10f0,
  addr% B9057 + 0x1130, addr% B9057 + 0x1148, addr% B9057 + 0x1188, addr% B9057 + 0x11a0, addr% B9057 + 0x11c8, addr% B9057 + 0x11f4, addr% B9057 + 0x1210, addr% B9057 + 0x1230,
  addr% B9057 + 0x1260, addr% B9057 + 0x12a0, addr% B9057 + 0x12b8, addr% B9057 + 0x1304, addr% B9057 + 0x1330, addr% B9057 + 0x137c, addr% B9057 + 0x1394, addr% B9057 + 0x13d4,
  addr% B9057 + 0x13ec, addr% B9057 + 0x1418, addr% B9057 + 0x143c, addr% B9057 + 0x1468, addr% B9057 + 0x14bc, addr% B9057 + 0x14f0, addr% B9057 + 0x1524, addr% B9057 + 0x1550,
  addr% B9057 + 0x159c, addr% B9057 + 0x15c8, addr% B9057 + 0x161c, addr% B9057 + 0x1634, addr% B9057 + 0x1688, addr% B9057 + 0x16a0, addr% B9057 + 0x16e0, addr% B9057 + 0x16f8,
  addr% B9057 + 0x1744, addr% B9057 + 0x175c, addr% B9057 + 0x178c, addr% B9057 + 0x17cc, addr% B9057 + 0x1804, addr% B9057 + 0x182c, addr% B9057 + 0x1848, addr% B9057 + 0x1874,
  addr% B9057 + 0x18c0, addr% B9057 + 0x18d8, addr% B9057 + 0x18fc, addr% B9057 + 0x1c08, addr% B9057 + 0x1cd4, addr% B9057 + 0x1d8c, addr% B9057 + 0x1e14, addr% B9057 + 0x1e50,
  addr% B9057 + 0x1f74, addr% B9057 + 0x2030, addr% B9057 + 0x2148, addr% B9057 + 0x22f0, addr% B9057 + 0x2324, addr% B9057 + 0x23e4, addr% B9057 + 0x26c0, addr% B9057 + 0x2714,
  addr% B9057 + 0x2778, addr% B9057 + 0x29a4, addr% B9057 + 0x29f4, addr% B9057 + 0x2a54, addr% B9057 + 0x2dc4, addr% B9057 + 0x3314, addr% B9057 + 0x33d4, addr% B9057 + 0x3714,
  addr% B9057 + 0x3754, addr% B9057 + 0x37ac, addr% B9057 + 0x413c, addr% B9057 + 0x4188, addr% B9057 + 0x41dc, addr% B9057 + 0x4b38, addr% B9057 + 0x50a0, addr% B9057 + 0x5664,
  addr% B9057 + 0x56f0, addr% B9057 + 0x5ae4, addr% B9057 + 0x5b84, addr% B9057 + 0x6648, addr% B9057 + 0x7428, addr% B9057 + 0x7584, addr% B9057 + 0x781c, addr% B9057 + 0x7a70,
  addr% B9057 + 0x7ac4, addr% B9057 + 0x7b28, addr% B9057 + 0x81d8, addr% B9057 + 0x821c, addr% B9057 + 0x8270, addr% B9057 + 0x8870]

/-- The `mem.swap` calls' return addresses (61; the tail call at `B9057+0x88c4` is `Plan.tail`). -/
def swapRets : List Nat := [
  addr% B9057 + 0x98, addr% B9057 + 0xc8, addr% B9057 + 0x20c, addr% B9057 + 0x2e0, addr% B9057 + 0x318, addr% B9057 + 0x360, addr% B9057 + 0x39c, addr% B9057 + 0x3e0,
  addr% B9057 + 0x434, addr% B9057 + 0x4a8, addr% B9057 + 0x51c, addr% B9057 + 0x5ac, addr% B9057 + 0x5ec, addr% B9057 + 0x6c0, addr% B9057 + 0x6f4, addr% B9057 + 0x734,
  addr% B9057 + 0x808, addr% B9057 + 0x868, addr% B9057 + 0x8c4, addr% B9057 + 0x974, addr% B9057 + 0x9ec, addr% B9057 + 0xa60, addr% B9057 + 0xb44, addr% B9057 + 0xb7c,
  addr% B9057 + 0xbb0, addr% B9057 + 0xc28, addr% B9057 + 0xc74, addr% B9057 + 0xce0, addr% B9057 + 0xd1c, addr% B9057 + 0xd48, addr% B9057 + 0xdbc, addr% B9057 + 0xe34,
  addr% B9057 + 0xec4, addr% B9057 + 0xef8, addr% B9057 + 0xf38, addr% B9057 + 0xf84, addr% B9057 + 0xfec, addr% B9057 + 0x1030, addr% B9057 + 0x10a8, addr% B9057 + 0x1114,
  addr% B9057 + 0x116c, addr% B9057 + 0x124c, addr% B9057 + 0x1278, addr% B9057 + 0x12d0, addr% B9057 + 0x12e8, addr% B9057 + 0x1360, addr% B9057 + 0x13b8, addr% B9057 + 0x148c,
  addr% B9057 + 0x1508, addr% B9057 + 0x153c, addr% B9057 + 0x15b4, addr% B9057 + 0x15ec, addr% B9057 + 0x1658, addr% B9057 + 0x16c4, addr% B9057 + 0x1728, addr% B9057 + 0x17b0,
  addr% B9057 + 0x17e4, addr% B9057 + 0x1860, addr% B9057 + 0x18a4, addr% B9057 + 0x759c, addr% B9057 + 0x75c4]

/-- The `memcpy` calls' return addresses (20). -/
def cpyRets : List Nat := [
  addr% B9057 + 0x1a98, addr% B9057 + 0x1ab8, addr% B9057 + 0x1c70, addr% B9057 + 0x1c98, addr% B9057 + 0x1e98, addr% B9057 + 0x1ed0, addr% B9057 + 0x1f00, addr% B9057 + 0x1fcc,
  addr% B9057 + 0x1fec, addr% B9057 + 0x2214, addr% B9057 + 0x2234, addr% B9057 + 0x227c, addr% B9057 + 0x246c, addr% B9057 + 0x24b0, addr% B9057 + 0x2cb8, addr% B9057 + 0x3350,
  addr% B9057 + 0x49b0, addr% B9057 + 0x52e0, addr% B9057 + 0x5c70, addr% B9057 + 0x5cc4]

/-- The `memset` call's return address. -/
def setRets : List Nat := [
  addr% B9057 + 0x2558]

/-- The `mergeInPlace__anon_9098` calls' return addresses (in-place branch). -/
def mipRets : List Nat := [
  addr% B9057 + 0x5bec, addr% B9057 + 0x74bc]

/-- The callee of the call returning to `r` (`mergeInPlace__anon_9098` is added with its spec). -/
def calleeAt (r : Nat) : Option (Callee Machine imageC) :=
  if r ∈ ltRets then some ltC else if r ∈ swapRets then some swapC
  else if r ∈ cpyRets then some (Callee.memcpy _ _) else if r ∈ setRets then some memsetC
  else none

/-- The tail callee at `pc`: `mem.swap` (the short arms' final `swap(0, 1)`). -/
def tailAt (pc : Nat) : Option (Callee Machine imageC) :=
  if pc = MemSwap.C9080.entry then some swapC else none

end ZesuExec.Fn.SortBlock.C9057
