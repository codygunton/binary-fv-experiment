import ZesuExec.Fn.BaLessThan.Spec
import ZesuExec.Fn.MergeInPlace.Cuts
import ZesuExec.Image.Names

/-!
# `computeHash…lessThan`: cut points, states and runs

The function has no loop, but a run from the entry alone does not end: after each byte
comparison `sltu a1, x, y` the code tests `a1 = 0` and `a1 = 1`, and the executor does not know
that `sltu` is `0` or `1`, so the path with `a1 ∉ {0, 1}` continues and the paths double at each
of the 20 bytes. The cut points stop that: one at the start of each byte comparison
`k = 2 … 19` (`cB k`; bytes 0 and 1 are compared on the entry's run) and one at the epilogue
join `L5392+0x3a0` (`cEp`), where `a0` holds the result. Every run then has at most four leaves:
equal (to the next byte), below (to the epilogue), above (through `li a0, 0` to the epilogue),
and the infeasible `sltu ∉ {0, 1}`.

States: the entry `S0` (region 0 the frame, regions 1 and 2 the two address fields); the byte
cuts `SF` (the frame; `sp` = `.ptr 0 0`, `s0` = `.ptr 0 208`; the bytes still to compare are in
registers and frame slots, `Loc`); the epilogue `SE` (the frame with the saved registers as
`known` words `var (32 + r)`).
-/

namespace ZesuExec.Fn.BaLessThan
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

def frameR : Region := ⟨some fs, 16, true⟩
def fieldR : Region := ⟨some klen, 1, false⟩

/-- (frame offset, register) of each register the prologue saves (`ra`, `s0`–`s11`). -/
def saved : List (Nat × Nat) :=
  [(0xc8, 1), (0xc0, 8), (0xb8, 9), (0xb0, 18), (0xa8, 19), (0xa0, 20), (0x98, 21), (0x90, 22),
   (0x88, 23), (0x80, 24), (0x78, 25), (0x70, 26), (0x68, 27)]

def S0 : SState :=
  entryState (ovL [(2, .ptr 0 fs), (10, .ptr 1 (-80)), (11, .ptr 2 (-80))]) [frameR, fieldR, fieldR] []
def SF : SState := entryState (ovL [(2, .ptr 0 0), (8, .ptr 0 fs)]) [frameR] []
def knownE : List Write := saved.map fun s => ⟨0, s.1, 8, .var (32 + s.2)⟩
def SE : SState := entryState (ovL [(2, .ptr 0 0)]) [frameR] knownE

def env0 (m : Machine) : Env :=
  entryEnv m [(frame m, fs), (m.reg 10 + w off, klen), (m.reg 11 + w off, klen)]
def envF (mh : Machine) : Env := entryEnv mh [(mh.reg 2, fs)]
def envE (m mh : Machine) : Env :=
  (entryEnv mh [(frame m, fs)]).setVars 32 fun k => m.reg (Fin.ofNat 32 k)

/-! ## Cut points -/

/-- Start of the comparison of byte `k` (`2 ≤ k ≤ 19`). -/
def pcB : Nat → Nat
  | 2 => addr% L5392 + 0x158 | 3 => addr% L5392 + 0x178 | 4 => addr% L5392 + 0x194 | 5 => addr% L5392 + 0x1b0 | 6 => addr% L5392 + 0x1cc
  | 7 => addr% L5392 + 0x1e8 | 8 => addr% L5392 + 0x204 | 9 => addr% L5392 + 0x220 | 10 => addr% L5392 + 0x23c | 11 => addr% L5392 + 0x258
  | 12 => addr% L5392 + 0x274 | 13 => addr% L5392 + 0x290 | 14 => addr% L5392 + 0x2b4 | 15 => addr% L5392 + 0x2e0
  | 16 => addr% L5392 + 0x30c | 17 => addr% L5392 + 0x338 | 18 => addr% L5392 + 0x364 | _ => addr% L5392 + 0x390

def epi : Nat := addr% L5392 + 0x3a0

def cutPcs : List Nat := entry :: (List.range' 2 18).map pcB ++ [epi]

sym_run runE := run zesuImage cutPcs 400 entry S0
sym_run runB2 := run zesuImage cutPcs 400 (pcB 2) SF
sym_run runB3 := run zesuImage cutPcs 400 (pcB 3) SF
sym_run runB4 := run zesuImage cutPcs 400 (pcB 4) SF
sym_run runB5 := run zesuImage cutPcs 400 (pcB 5) SF
sym_run runB6 := run zesuImage cutPcs 400 (pcB 6) SF
sym_run runB7 := run zesuImage cutPcs 400 (pcB 7) SF
sym_run runB8 := run zesuImage cutPcs 400 (pcB 8) SF
sym_run runB9 := run zesuImage cutPcs 400 (pcB 9) SF
sym_run runB10 := run zesuImage cutPcs 400 (pcB 10) SF
sym_run runB11 := run zesuImage cutPcs 400 (pcB 11) SF
sym_run runB12 := run zesuImage cutPcs 400 (pcB 12) SF
sym_run runB13 := run zesuImage cutPcs 400 (pcB 13) SF
sym_run runB14 := run zesuImage cutPcs 400 (pcB 14) SF
sym_run runB15 := run zesuImage cutPcs 400 (pcB 15) SF
sym_run runB16 := run zesuImage cutPcs 400 (pcB 16) SF
sym_run runB17 := run zesuImage cutPcs 400 (pcB 17) SF
sym_run runB18 := run zesuImage cutPcs 400 (pcB 18) SF
sym_run runB19 := run zesuImage cutPcs 400 (pcB 19) SF
sym_run runEp := run zesuImage cutPcs 400 epi SE

end ZesuExec.Fn.BaLessThan
