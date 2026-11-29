import ZesuExec.Fn.AeLessThan.Spec
import ZesuExec.Fn.MergeInPlace.Cuts

/-!
# `buildAccessedEntries…lt`: cut points, states and runs

As in `BaLessThan/Runs.lean` (the same code at `0x8007cdbc`, every pc `0x843c` higher there):
a run from the entry alone does not end, since after each byte comparison `sltu a1, x, y` the
executor does not know that `a1 ∈ {0, 1}`. One cut at the start of each byte comparison
`k = 2 … 19` (`pcB k`; bytes 0 and 1 are compared on the entry's run) and one at the epilogue
join `0x80074d20` (`epi`), where `a0` holds the result. Every run has at most four leaves:
equal (to the next byte), below (to the epilogue), above (through `li a0, 0` to the epilogue),
and the infeasible `sltu ∉ {0, 1}`.

States: the entry `S0` (region 0 the frame, regions 1 and 2 the two address fields); the byte
cuts `SF` (the frame; `sp` = `.ptr 0 0`, `s0` = `.ptr 0 208`); the epilogue `SE` (the frame with
the saved registers as `known` words `var (32 + r)`).
-/

namespace ZesuExec.Fn.AeLessThan
open ZesuExec ZesuExec.Sym
open ZesuExec.Fn.MergeInPlace (ovL)

def frameR : Region := ⟨some fs, 16, true⟩
def fieldR : Region := ⟨some klen, 1, false⟩

/-- (frame offset, register) of each register the prologue saves (`ra`, `s0`–`s11`). -/
def saved : List (Nat × Nat) :=
  [(0xc8, 1), (0xc0, 8), (0xb8, 9), (0xb0, 18), (0xa8, 19), (0xa0, 20), (0x98, 21), (0x90, 22),
   (0x88, 23), (0x80, 24), (0x78, 25), (0x70, 26), (0x68, 27)]

def S0 : SState :=
  entryState (ovL [(2, .ptr 0 fs), (10, .ptr 1 (-4)), (11, .ptr 2 (-4))]) [frameR, fieldR, fieldR] []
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
  | 2 => 0x80074ad8 | 3 => 0x80074af8 | 4 => 0x80074b14 | 5 => 0x80074b30 | 6 => 0x80074b4c
  | 7 => 0x80074b68 | 8 => 0x80074b84 | 9 => 0x80074ba0 | 10 => 0x80074bbc | 11 => 0x80074bd8
  | 12 => 0x80074bf4 | 13 => 0x80074c10 | 14 => 0x80074c34 | 15 => 0x80074c60
  | 16 => 0x80074c8c | 17 => 0x80074cb8 | 18 => 0x80074ce4 | _ => 0x80074d10

def epi : Nat := 0x80074d20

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

end ZesuExec.Fn.AeLessThan
