import ZesuExec.Sym.Exec
import ZesuExec.Fn.F2.Addr
import ZesuExec.Test.Addrs
import ZesuExec.Platform

/-!
# Executor tests (plan S4 step 4)

For each form, `stepI` on a symbolic state with literal registers and one 64-byte RAM region
agrees with `Machine.exec` on the matching concrete machine (registers, `pc`, and the region's
bytes); the S12 forms are tested at more than one operand shape. Then the words that do not
decode (`memcpy`'s `csrrs`, an `unimp`): `run` stops there with a leaf whose obligation
`unreachable` never holds. Then the refusals: a store one past the end of a region and a two-byte
load past the end return `none`.
-/

namespace ZesuExec.Test.SymTest
open ZesuExec ZesuExec.Sym ZesuExec.Machine

def ramBase : Nat := plat% ramAddr
def pc0 : Nat := addr% F2

/-- Concrete register values: `x5` points 8 bytes into the region, the rest are literals. -/
def regVal (i : Nat) : Nat :=
  if i = 0 then 0 else if i = 5 then ramBase + 8 else 0x1234567 * i + 0xff00000000000000 * (i % 3)

def mem0Byte (j : Nat) : Nat := (j * 37 + 11) % 256

def env : Env where
  vars := fun _ => 0
  regions := [(BitVec.ofNat 64 ramBase, 64)]
  mem0 := fun _ j => BitVec.ofNat 8 (mem0Byte j)

def S0 : SState where
  regs := (List.range 32).map fun i => if i = 5 then .ptr 0 8 else .lit (regVal i)
  mem := []
  known := []
  regions := [⟨some 64, 16, true⟩]
  steps := 0

def m0 : Machine where
  regs := fun i => BitVec.ofNat 64 (regVal i.val)
  pc := BitVec.ofNat 64 pc0
  mem := fun a =>
    if ramBase ≤ a.toNat ∧ a.toNat < ramBase + 64 then some (BitVec.ofNat 8 (mem0Byte (a.toNat - ramBase)))
    else none

/-- `stepI` and `exec` agree on registers, `pc` (when the exit is a known address) and the
region's bytes. -/
def agrees (i : Instr) : Bool :=
  match stepI zesuEmpty pc0 i S0, m0.exec i with
  | some (S', e, _), some m' =>
    (List.range 32).all (fun j => (S'.reg j).eval env == m'.reg ⟨j % 32, Nat.mod_lt _ (by decide)⟩) &&
    (List.range 64).all (fun j => some (memByte env S'.mem 0 j) == m'.mem (BitVec.ofNat 64 (ramBase + j))) &&
    (match e with
     | .next p => m'.pc.toNat == p
     | .branch c t f => m'.pc.toNat == if c.eval env then t else f
     | .call t _ => m'.pc.toNat == t
     | .callInd t _ | .ret t | .jumpInd t => m'.pc == t.eval env)
  | _, _ => false
where zesuEmpty : Image := ⟨[], []⟩

def forms : List Instr :=
  [.lui 7 0x12345, .auipc 7 0x00012, .jal 1 0x00100, .jalr 1 5 (-8), .beq 6 6 16, .bne 6 7 16,
   .blt 6 7 (-16), .bltu 6 7 16, .bgeu 6 7 16, .lb 7 5 3, .lbu 7 5 3, .lhu 7 5 2, .lw 7 5 4,
   .ld 7 5 8, .sb 5 9 1, .sh 5 9 2, .sw 5 9 4, .sd 5 9 (-8), .addi 7 6 (-1), .andi 7 6 0x0f0,
   .xori 7 6 (-1), .sltiu 7 6 5, .slli 7 6 13, .srli 7 6 61, .add 7 6 8, .sub 7 6 8, .and 7 6 8,
   .or 7 6 8, .sll 7 6 8, .sltu 7 6 8, .mul 7 6 8, .mulhu 7 6 8, .xor 7 6 8, .addiw 7 6 (-1),
   .bge 6 7 16, .bge 7 6 (-16), .lwu 7 5 4, .srliw 7 6 3, .srliw 7 6 0, .subw 7 6 8,
   .lh 7 5 2, .lh 7 5 3, .ori 7 6 0x080, .ori 7 6 (-2), .srl 7 6 8, .divu 7 6 8, .divu 7 6 0,
   .remu 7 8 6, .remu 7 6 0, .slliw 7 6 24, .slliw 7 6 0, .slti 7 6 0, .slti 7 3 5,
   .slt 7 6 8, .slt 7 0 4, .srai 7 6 63, .srai 7 6 0, .rev8 7 6, .rev8 7 0, .maxu 7 6 8,
   .maxu 7 0 6, .pack 7 6 8, .packh 7 6 8, .bext 7 6 8, .bext 7 6 0, .bset 7 6 8,
   .bclri 7 6 63, .bclri 7 6 0, .clz 7 6, .clz 7 0]

theorem forms_count : forms.length = 70 := by decide

/-- `jalr` to a literal target (`x5` replaced by a literal) exercises the literal branch. -/
theorem jalr_literal_agrees :
    agrees (.jalr 0 6 0) = false ∧ agrees (.jalr 0 0 0x100) = true := by decide +kernel

theorem all_forms_agree : forms.all agrees = true := by decide +kernel

/-- The `csrrs` word of `memcpy` does not decode: `run` stops with an infeasibility leaf. -/
theorem csrrs_unreachable :
    run ⟨[⟨addr% memcpy + 0x4, [0x8135a073]⟩], []⟩ [] 4 addr% memcpy + 0x4 S0 =
      some [⟨S0, .at addr% memcpy + 0x4, [], [.unreachable addr% memcpy + 0x4]⟩] := by decide +kernel

/-- An `unimp` (`csrrw zero, cycle, zero`, word `0xc0001073` at `core.panicking.panic_nounwind_fmt+0x0` in the ELF) behind
`beq x5, zero, +8` (`x5` a pointer, so the branch forks; its target is a cut): the taken path
ends at the cut with no obligation, the fall-through path at the `unimp` with `unreachable`,
under the negated condition. -/
theorem unimp_unreachable :
    (run ⟨[⟨addr% core.panicking.assert_failed + 0x1c, [0x00028463, 0xc0001073, 0x00000013]⟩], []⟩ [addr% core.panicking.panic_bounds_check] 8 addr% core.panicking.assert_failed + 0x1c
        S0).map (·.map fun l => (l.exit, l.conds, l.obligs)) =
      some [(.at addr% core.panicking.panic_bounds_check, [.eq (.ptr 0 8) (.lit 0)], []),
        (.at addr% core.panicking.panic_nounwind_fmt, [.ne (.ptr 0 8) (.lit 0)], [.unreachable addr% core.panicking.panic_nounwind_fmt])] := by
  decide +kernel

/-- The obligation of such a leaf is never met. -/
theorem unreachable_never_holds (env : Env) (pc : Nat) : ¬ (Oblig.unreachable pc).holds env :=
  fun h => h

/-- A store at `ptr r (size r)` is refused. -/
theorem store_past_end_refused : storeSym S0 (.ptr 0 64) 1 (.lit 0) = none := by decide +kernel

/-- A two-byte load at an odd offset is accepted (`Machine.load` takes misaligned ranges). -/
theorem odd_halfword_accepted : (loadSym ⟨[], []⟩ S0 (.ptr 0 9) 2).isSome = true := by decide +kernel

/-- A two-byte load that runs past the region's end is refused. -/
theorem halfword_past_end_refused : loadSym ⟨[], []⟩ S0 (.ptr 0 63) 2 = none := by decide +kernel

/-- `base + counter` with `base = p - counter` folds to the pointer `p`, in both orders (S28). -/
theorem add_fold_left : mkAdd (.bin .sub (.ptr 0 0) (.var 13)) (.var 13) = .ptr 0 0 := by decide
theorem add_fold_right : mkAdd (.var 13) (.bin .sub (.ptr 0 0) (.var 13)) = .ptr 0 0 := by decide
/-- A different counter does not fold. -/
theorem add_fold_other : mkAdd (.bin .sub (.ptr 0 0) (.var 13)) (.var 14) =
    .bin .add (.bin .sub (.ptr 0 0) (.var 13)) (.var 14) := by decide

end ZesuExec.Test.SymTest
