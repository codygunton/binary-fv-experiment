import Evm.Evm.Gas

/-!
# EVM frame model for `runDispatch` (plan S34 step 3; draft, unreviewed, tier 2)

EVM-Sail's interpreter (`Evm/Evm/Interpreter.lean:496`, `interpret`) keeps the frame in Sail
registers (`pc`, `gas_remaining`, `stack_top`, `evm_memory`, `frame_status`) and the stack and
memory bytes in the host (`Evm/HostAxioms.lean`). One loop iteration is `fetch` (`:250`) then
`execute` (`Evm/Evm/Execute.lean:3809`): `validate_stack` with the opcode's `(delta, alpha)`
(`opcode_stack_effect`, `:2874`; `Evm/Evm/Machine.lean`), then `execute_opcode`. A `Frame` below is
that state with the stack as a list (top first) and the memory as bytes; until the abstraction
from EVM-Sail's `HostState` (model M7 of `OPEN/top/MEANING.md`) exists, the per-opcode steps
below transcribe the EVM-Sail definitions over it, using EVM-Sail's own pure functions:
`alu_add` (`Evm/Prelude.lean:424`), `G_verylow` (`Evm/Evm/Gas.lean:431`), `mem_cost` (`:669`),
`memory_word_count` (`:646`), `memory_required_size` (`:676`). Representation choices:

* the exception kind is dropped: `Exceptional k` is observed only as "not succeeded"
  (`frame_succeeded`, `Evm/Evm/Interpreter.lean:323-328`), and every exceptional halt sets the
  gas to `GAS_ZERO` (`exc_halt`, `Evm/Evm/Machine.lean`). `excHalt` keeps the frame otherwise;
  after an exceptional halt only `gas` and `running` are compared (`Sim`);
* memory is kept as the active word count `memWords` (`memory_word_count` of EVM-Sail's byte
  high-water mark: every cost and `MSIZE` read only that count) and the bytes, zero outside;
* `fatal` is EVM-Sail's `fatal_error ExecutionInvalid` (a memory range beyond `2^32 - 1` in
  `memory_access`, `Evm/Evm/Gas.lean:684`).

`ZStep` adds one Zesu-only transition to EVM-Sail's: `MLOAD` whose expansion the gas pays for
but whose buffer allocation fails halts exceptionally (`memory.zig:303-317`: `expandWithGas`
returns false, `opMload` halts with `out_of_gas`). It is listed in `DECISIONS.md` as a possible
Zesu divergence (resource exhaustion).
-/

namespace ZesuExec.Fn.Interp
open Evm.Functions (alu_add G_verylow mem_cost memory_word_count memory_required_size)

/-- EVM-Sail's operand-stack limit (`STACK_LIMIT`, `Evm/Evm/Machine.lean:118`). -/
def stackLimit : Nat := 1024

/-- Big-endian value of the `n` bytes `f k, …, f (k+n-1)`. -/
def beVal (f : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f k * 256 ^ n + beVal f (k + 1) n

structure Frame where
  code : List Nat
  pc : Nat
  gas : Nat
  /-- top first -/
  stack : List Nat
  memWords : Nat
  mem : Nat → Nat
  running : Bool
  fatal : Bool := false

namespace Frame

/-- The opcode `fetch` reads: the code byte, `STOP` (`0`) past the end. -/
def op (F : Frame) : Nat := F.code.getD F.pc 0

/-- An exceptional halt (`exc_halt`): all gas consumed. -/
def excHalt (F : Frame) : Frame := { F with gas := 0, running := false }

/-- `ADD` (`execute_add`, `Execute.lean:162`; `(delta, alpha) = (2, 1)`). -/
def stepAdd (F : Frame) : Frame :=
  let F1 := { F with pc := F.pc + 1 }
  match F.stack with
  | a :: b :: r =>
    if G_verylow ≤ F.gas then { F1 with gas := F.gas - G_verylow, stack := alu_add a b :: r }
    else F1.excHalt
  | _ => F1.excHalt

/-- `PUSH1` (`fetch` with `size = 1`: the immediate is the next code byte, `0` past the end
(`read_push`); `execute_push`, `Execute.lean:1581`; `(delta, alpha) = (0, 1)`). -/
def stepPush1 (F : Frame) : Frame :=
  let F1 := { F with pc := F.pc + 2 }
  if stackLimit < F.stack.length + 1 then F1.excHalt
  else if G_verylow ≤ F.gas then
    { F1 with gas := F.gas - G_verylow, stack := F.code.getD (F.pc + 1) 0 :: F.stack }
  else F1.excHalt

/-- EVM-Sail's `memory_expansion_cost` over the active word count. -/
def expCost (memWords required : Nat) : Nat :=
  if memory_word_count required ≤ memWords then 0
  else mem_cost (memory_word_count required) - mem_cost memWords

/-- `MLOAD` (`execute_mload`, `Execute.lean:1142`; `(delta, alpha) = (1, 1)`). -/
def stepMload (F : Frame) : Frame :=
  let F1 := { F with pc := F.pc + 1 }
  match F.stack with
  | off :: r =>
    if G_verylow ≤ F.gas then
      let g1 := F.gas - G_verylow
      let req := memory_required_size off 32
      let c := expCost F.memWords req
      if c ≤ g1 then
        if off ≤ 2 ^ 32 - 1 ∧ 32 ≤ 2 ^ 32 - 1 - off then
          let W := max F.memWords (memory_word_count req)
          { F1 with gas := g1 - c, memWords := W,
                    stack := beVal F.mem off 32 :: r }
        else { F1 with gas := g1 - c, fatal := true, running := false }
      else F1.excHalt
    else F1.excHalt
  | [] => F1.excHalt

end Frame

/-- One EVM-Sail interpreter iteration of a running frame, for the opcodes this probe covers. -/
inductive SailStep : Frame → Frame → Prop
  | add {F} : F.running → F.op = 0x01 → SailStep F F.stepAdd
  | mload {F} : F.running → F.op = 0x51 → SailStep F F.stepMload
  | push1 {F} : F.running → F.op = 0x60 → SailStep F F.stepPush1

/-- `SailStep`, plus Zesu's `MLOAD` halt on a failed buffer allocation (module doc). -/
inductive ZStep : Frame → Frame → Prop
  | sail {F G} : SailStep F G → ZStep F G
  | mloadExhaust {F} {off : Nat} {r : List Nat} : F.running → F.op = 0x51 →
      F.stack = off :: r → ZStep F { F with pc := F.pc + 1 }.excHalt

/-- Finite sequences of `ZStep`. -/
inductive Steps : Frame → Frame → Prop
  | refl (F) : Steps F F
  | tail {F G H} : Steps F G → ZStep G H → Steps F H

theorem Steps.trans {F G H : Frame} (h1 : Steps F G) (h2 : Steps G H) : Steps F H := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

/-- A Zesu frame `G` represents the model frame `F`: equal while running; after an exceptional
halt only the halt and the zero gas are compared. -/
def Sim (F G : Frame) : Prop :=
  if F.running then G = F else G.running = false ∧ G.gas = 0 ∧ F.gas = 0 ∧ F.fatal = false

end ZesuExec.Fn.Interp
