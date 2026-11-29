import ZesuExec.Fn.SortBlock.C9057.Runs

/-!
# `sort.block.block__anon_9057`: the start state of the inlined element copies (programme plan S28)

`mergeInto` and `mergeExternal` copy one 24-byte element by three `ld`/`sd` pairs after the
comparator (where 10553 calls `memcpy`/`memmove`). A run from such a comparator's return reads
one of the two compared elements and writes the destination: `SEl r0 r1 rd` has region 0 the
element at register `r0`, region 1 the one at `r1` (both read-only), region 2 the destination at
`rd` (writable) and region 3 the frame below the cache (`frameLoR`: 392 bytes, every slot the
merge loops use; `sp`, `s0` in it). The cache (frame offsets 392 … 12680) is a destination or a
source there, never frame region 3.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym

/-- One element read (`ld`). -/
def elemR : Region := ⟨some 24, 1, false⟩
/-- The destination element. -/
def elemW : Region := ⟨some 24, 1, true⟩
/-- The frame below the cache. -/
def frameLoR : Region := ⟨some 392, 16, true⟩

/-- The element copies' start state. -/
def SEl (r0 r1 rd : Nat) : SState :=
  entryState (fun i => if i = r0 then some (.ptr 0 0) else if i = r1 then some (.ptr 1 0)
    else if i = rd then some (.ptr 2 0) else if i = 2 then some (.ptr 3 0)
    else if i = 8 then some (.ptr 3 cfg.fs) else none) [elemR, elemR, elemW, frameLoR] []

def envEl (r0 r1 rd : Nat) (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 r0), 24), (mh.reg (Fin.ofNat 32 r1), 24),
    (mh.reg (Fin.ofNat 32 rd), 24), (frame cfg m, 392)]

/-- The inlined `mem.reverse` loops of the 2-way branch's rotation swap two elements per
iteration: region 0 the element at `rX - oX`, region 1 the other at `rY - oY`, region 2 the
frame. -/
def SSw (rX oX rY oY : Nat) : SState :=
  entryState (fun i => if i = rX then some (.ptr 0 (oX : Int)) else if i = rY then some (.ptr 1 (oY : Int))
    else if i = 2 then some (.ptr 2 0) else if i = 8 then some (.ptr 2 cfg.fs) else none)
    [elemW, elemW, frameR cfg] []

def envSw (rX oX rY oY : Nat) (m mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 rX) - w oX, 24), (mh.reg (Fin.ofNat 32 rY) - w oY, 24),
    (frame cfg m, cfg.fs)]

end ZesuExec.Fn.SortBlock.C9057
