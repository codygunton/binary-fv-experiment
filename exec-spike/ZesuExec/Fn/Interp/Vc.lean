import ZesuExec.Fn.Interp.Runs
import ZesuExec.Vc.Assemble

/-!
# `runDispatch` in the obligation framework (plan S34 step 3; probe)

`σ : Sig`. Every cut's environment is `entryEnv mh` over the regions of its state: `shapeH` (the
frame, the `Interpreter`, the context, the code bytes, the dispatch table) plus, inside a probed
handler, its stack slots. The plan runs over `image` (the function's code and `RD.jt0`).
Assertions:

* entry: `mh = σ.m` and `PreAt image σ`;
* the dispatch head (`disp`, after `ld a0, 488(s1)`): `Inv`, `a0` the `pc` field, running, and the
  frame reached from the entry frame by `Steps`;
* a handler head `pc` (`HA pc`): `Inv`, running, `Steps` to the current frame, and the table word
  of the frame's opcode is `pc`;
* a handler's join `D` (`DA pc`): `Inv` and some `F` reached by `Steps` with `Sim F` (current);
* the epilogue: `Inv`, `Sim` and halted;
* inside `ADD` / `PUSH1` (`AddBA`, `PushBA`): the frame `F` of the handler's head with the
  `pc` and static gas already charged, and the registers the rest of the handler reads.

Budgets: `K·(gas + 1) + r` with `K = 2^40` and `r` falling along every leaf (`gas` the
`gas.remaining` field); every handler that loops back charges at least one unit of gas.
Cuts in plan order `cutPcs` (`Runs.lean`); this probe's plan lists the cuts up to `PUSH1`'s
join. Handler heads other than `ADD` and `PUSH1` have no runs yet (`leaves = []`) and their items
are not claimed.
-/

namespace ZesuExec.Fn.Interp
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine

/-! ## The dispatch table and the loop registers -/

/-- The dispatch table `RD.jt0`. -/
def tbl : Nat := sym% RD.jt0

/-- The table word for opcode `op`: the handler `continue :sw` jumps to. -/
def tgt (op : Nat) : Nat :=
  (ofBytesLE (byteList (fun j => BitVec.ofNat 8 ((image.rodataByte? (tbl + 8 * op + j)).getD 0)) 0 8)).toNat

/-- The callee-saved registers and their frame slots (`ra`, `s0`–`s11` at `1000 - 8 k`). -/
def saved : List (Nat × Nat) :=
  [(1000, 1), (992, 8), (984, 9), (976, 18), (968, 19), (960, 20), (952, 21), (944, 22),
    (936, 23), (928, 24), (920, 25), (912, 26), (904, 27)]

/-- The registers the loop keeps. -/
def Rg (σ : Sig) (mh : Machine) : Prop :=
  mh.reg 2 = σ.frame ∧ mh.reg 8 = σ.m.reg 2 ∧ mh.reg 9 = σ.I ∧ mh.reg 18 = σ.C ∧
  mh.reg 21 = codePtr mh σ.I ∧ mh.reg 22 = codeLen mh σ.I ∧ mh.reg 24 = w tbl ∧
  mh.reg 19 = w (specB mh σ.I).toNat ∧
  ∀ s ∈ saved, FrameU64 mh σ.frame s.1 (σ.m.reg (Fin.ofNat 32 s.2))

/-! ## Environments -/

def shapeH (σ : Sig) (mh : Machine) : List (Word × Nat) :=
  [(σ.frame, fs), (σ.I, 688), (σ.C, 16), (codePtr mh σ.I, (codeLen mh σ.I).toNat), (w tbl, 2048)]

def envH (σ : Sig) (mh : Machine) : Env := entryEnv mh (shapeH σ mh)

/-- `ADD`'s two top slots: `a1 − 64`. -/
def envAddB (σ : Sig) (mh : Machine) : Env := entryEnv mh (shapeH σ mh ++ [(mh.reg 11 - w 64, 64)])

/-- `PUSH1`'s new slot: `stack.data + 32·len`. -/
def envPushB (σ : Sig) (mh : Machine) : Env :=
  entryEnv mh (shapeH σ mh ++ [(dataF mh σ.I + w (32 * (lenF mh σ.I).toNat), 32)])

/-- The entry: the code length is `var 32`. -/
def envE (σ : Sig) (mh : Machine) : Env :=
  (entryEnv mh (shapeH σ mh)).setVars 32 fun _ => codeLen mh σ.I

/-! ## Assertions -/

/-- What every cut after the prologue keeps. -/
structure Inv (σ : Sig) (mh : Machine) : Prop where
  pre : PreAt image σ
  rg : Rg σ mh
  lay : Lay image σ mh
  fld : Fld σ mh
  pend : pendB mh σ.I &&& 3 = 0
  code : codePtr mh σ.I = codePtr σ.m σ.I ∧ codeLen mh σ.I = codeLen σ.m σ.I
  data : dataF mh σ.I = dataF σ.m σ.I
  so : SameOutside (Writes σ) σ.m mh

/-- The entry frame. -/
abbrev F0 (σ : Sig) : Frame := absF σ.m σ.I

def EntA (σ : Sig) (mh : Machine) : Prop := mh = σ.m ∧ mh.pc.toNat = entry ∧ PreAt image σ

def DispA (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = disp ∧ mh.reg 10 = pcF mh σ.I ∧ contB mh σ.I ≠ 0 ∧
    Steps (F0 σ) (absF mh σ.I)

def HA (pc : Nat) (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = pc ∧ contB mh σ.I ≠ 0 ∧ Steps (F0 σ) (absF mh σ.I) ∧
    tgt (absF mh σ.I).op = pc

def DA (pc : Nat) (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = pc ∧ ∃ F, Steps (F0 σ) F ∧ Sim F (absF mh σ.I)

def EpiA (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = epi ∧ (absF mh σ.I).running = false ∧
    ∃ F, Steps (F0 σ) F ∧ Sim F (absF mh σ.I)

/-- The frame of a handler's head after its `pc` increment and static gas. -/
def Charged (F : Frame) : Frame := { F with pc := F.pc + 1, gas := F.gas - 3 }

def AddBA (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = addB ∧ mh.reg 10 = σ.I ∧
    mh.reg 11 = dataF mh σ.I + w (32 * (lenF mh σ.I).toNat) ∧
    mh.reg 7 = lenF mh σ.I - 1 ∧ 2 ≤ (lenF mh σ.I).toNat ∧ contB mh σ.I ≠ 0 ∧
    ∃ F, Steps (F0 σ) F ∧ F.running ∧ F.op = 0x01 ∧ 3 ≤ F.gas ∧ absF mh σ.I = Charged F

def PushBA (σ : Sig) (mh : Machine) : Prop :=
  Inv σ mh ∧ mh.pc.toNat = push1B ∧ mh.reg 10 = σ.I ∧ mh.reg 11 = lenF mh σ.I ∧
    mh.reg 12 = codePtr mh σ.I ∧ mh.reg 14 = codeLen mh σ.I ∧ (lenF mh σ.I).toNat < 1024 ∧
    contB mh σ.I ≠ 0 ∧
    ∃ F, Steps (F0 σ) F ∧ F.running ∧ F.op = 0x60 ∧ 3 ≤ F.gas ∧ absF mh σ.I = Charged F

/-! ## Budgets -/

def bud (r : Nat) (σ : Sig) (mh : Machine) : Nat := K * ((gasF mh σ.I).toNat + 1) + r

/-! ## Cuts -/

def cE : Cut Sig := ⟨entry, S0, EntA, envE, fun _ _ => bound⟩
def cDisp : Cut Sig := ⟨disp, SH, DispA, envH, bud 300⟩
def cEpi : Cut Sig := ⟨epi, SH, EpiA, envH, fun _ _ => 32⟩
def cH (pc : Nat) : Cut Sig := ⟨pc, SH, HA pc, envH, bud 200⟩
def cAddB : Cut Sig := ⟨addB, SAddB, AddBA, envAddB, bud 400⟩
def cAddD : Cut Sig := ⟨addD, SH, DA addD, envH, bud 300⟩
def cPushB : Cut Sig := ⟨push1B, SPushB, PushBA, envPushB, bud 400⟩
def cPushD : Cut Sig := ⟨push1D, SH, DA push1D, envH, bud 300⟩

def vcPlan : Plan Sig image where
  cuts := cE :: cDisp :: cEpi :: handlers.map cH ++ [cAddB, cAddD, cPushB, cPushD]
  fuel := 200
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = disp then runDisp_leaves
    else if pc = epi then runEpi_leaves else if pc = addH then runAddH_leaves
    else if pc = addB then runAddB_leaves else if pc = addD then runAddD_leaves
    else if pc = push1H then runPush1H_leaves else if pc = push1B then runPush1B_leaves
    else if pc = push1D then runPush1D_leaves else if pc = mloadH then runMloadH_leaves
    else []
  callee := fun _ => none
  Post := Post

zesu_plan RD := vcPlan

end ZesuExec.Fn.Interp
