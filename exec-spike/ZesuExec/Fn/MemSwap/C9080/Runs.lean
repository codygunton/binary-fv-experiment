import ZesuExec.Fn.MemSwap.C9080.Spec
import ZesuExec.Fn.MergeInPlace.Cuts

/-!
# `mem.swap__anon_9080`: states and runs

One cut point, the entry, with two states (alt cuts): `S0` for disjoint elements (region 0 the
frame, regions 1 and 2 the elements `a`, `b`) and `SQ` for `a = b` (region 1 the element, `a0`
and `a1` both its base). The run from either is straight line to the return: one leaf each.
-/

namespace ZesuExec.Fn.MemSwap.C9080
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

def frameR : Region := ⟨some fs, 16, true⟩
def elemR : Region := ⟨some E, 1, true⟩

def S0 : SState :=
  entryState (ovL [(2, .ptr 0 fs), (10, .ptr 1 0), (11, .ptr 2 0)]) [frameR, elemR, elemR] []
def SQ : SState :=
  entryState (ovL [(2, .ptr 0 fs), (10, .ptr 1 0), (11, .ptr 1 0)]) [frameR, elemR] []

def env0 (m : Machine) : Env := entryEnv m [(frame m, fs), (m.reg 10, E), (m.reg 11, E)]
def envQ (m : Machine) : Env := entryEnv m [(frame m, fs), (m.reg 10, E)]

def cutPcs : List Nat := [entry]

sym_run runE := run zesuImage cutPcs 200 entry S0
sym_run runQ := run zesuImage cutPcs 200 entry SQ

end ZesuExec.Fn.MemSwap.C9080
