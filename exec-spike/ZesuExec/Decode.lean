import ZesuExec.Machine

/-!
# The 55 RV64 instruction forms of the executor (F0–F6, `alloc`, `free`, and the S12/S12b forms)

`decodeNat` works on `Nat` with `/` and `%` so that kernel evaluation uses GMP arithmetic.
Every other word decodes to `none`.
-/

namespace ZesuExec

inductive Instr
  | lui (rd : Fin 32) (imm : BitVec 20)
  | auipc (rd : Fin 32) (imm : BitVec 20)
  | jal (rd : Fin 32) (imm : BitVec 21)
  | jalr (rd rs1 : Fin 32) (imm : BitVec 12)
  | beq (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | bne (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | blt (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | bltu (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | bgeu (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | lb (rd rs1 : Fin 32) (imm : BitVec 12)
  | lbu (rd rs1 : Fin 32) (imm : BitVec 12)
  | lhu (rd rs1 : Fin 32) (imm : BitVec 12)
  | lw (rd rs1 : Fin 32) (imm : BitVec 12)
  | ld (rd rs1 : Fin 32) (imm : BitVec 12)
  | sb (rs1 rs2 : Fin 32) (imm : BitVec 12)
  | sh (rs1 rs2 : Fin 32) (imm : BitVec 12)
  | sw (rs1 rs2 : Fin 32) (imm : BitVec 12)
  | sd (rs1 rs2 : Fin 32) (imm : BitVec 12)
  | addi (rd rs1 : Fin 32) (imm : BitVec 12)
  | andi (rd rs1 : Fin 32) (imm : BitVec 12)
  | xori (rd rs1 : Fin 32) (imm : BitVec 12)
  | sltiu (rd rs1 : Fin 32) (imm : BitVec 12)
  | slli (rd rs1 : Fin 32) (shamt : BitVec 6)
  | srli (rd rs1 : Fin 32) (shamt : BitVec 6)
  | add (rd rs1 rs2 : Fin 32)
  | sub (rd rs1 rs2 : Fin 32)
  | and (rd rs1 rs2 : Fin 32)
  | or (rd rs1 rs2 : Fin 32)
  | sll (rd rs1 rs2 : Fin 32)
  | sltu (rd rs1 rs2 : Fin 32)
  | mul (rd rs1 rs2 : Fin 32)
  | mulhu (rd rs1 rs2 : Fin 32)
  | xor (rd rs1 rs2 : Fin 32)
  | addiw (rd rs1 : Fin 32) (imm : BitVec 12)
  | bge (rs1 rs2 : Fin 32) (imm : BitVec 13)
  | lwu (rd rs1 : Fin 32) (imm : BitVec 12)
  | srliw (rd rs1 : Fin 32) (shamt : BitVec 5)
  | subw (rd rs1 rs2 : Fin 32)
  | lh (rd rs1 : Fin 32) (imm : BitVec 12)
  | ori (rd rs1 : Fin 32) (imm : BitVec 12)
  | srl (rd rs1 rs2 : Fin 32)
  | divu (rd rs1 rs2 : Fin 32)
  | remu (rd rs1 rs2 : Fin 32)
  | slliw (rd rs1 : Fin 32) (shamt : BitVec 5)
  | slti (rd rs1 : Fin 32) (imm : BitVec 12)
  | slt (rd rs1 rs2 : Fin 32)
  | srai (rd rs1 : Fin 32) (shamt : BitVec 6)
  | rev8 (rd rs1 : Fin 32)
  | maxu (rd rs1 rs2 : Fin 32)
  | pack (rd rs1 rs2 : Fin 32)
  | packh (rd rs1 rs2 : Fin 32)
  | bext (rd rs1 rs2 : Fin 32)
  | bset (rd rs1 rs2 : Fin 32)
  | bclri (rd rs1 : Fin 32) (shamt : BitVec 6)
  | clz (rd rs1 : Fin 32)
  deriving DecidableEq, Repr

namespace Decode

/-- Bits `[lo, lo+len)` of `w`. -/
def field (w lo len : Nat) : Nat := (w / 2 ^ lo) % 2 ^ len

def reg (w lo : Nat) : Fin 32 := ⟨field w lo 5, Nat.mod_lt _ (by decide)⟩

def immI (w : Nat) : BitVec 12 := BitVec.ofNat 12 (field w 20 12)
def immS (w : Nat) : BitVec 12 := BitVec.ofNat 12 (field w 25 7 * 32 + field w 7 5)
def immB (w : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (field w 31 1 * 4096 + field w 7 1 * 2048 + field w 25 6 * 32 + field w 8 4 * 2)
def immJ (w : Nat) : BitVec 21 :=
  BitVec.ofNat 21
    (field w 31 1 * 1048576 + field w 12 8 * 4096 + field w 20 1 * 2048 + field w 21 10 * 2)
def immU (w : Nat) : BitVec 20 := BitVec.ofNat 20 (field w 12 20)

end Decode

open Decode in
/-- Decoder for the 55 forms; any other word (including words `≥ 2^32`) is `none`. -/
def decodeNat (w : Nat) : Option Instr :=
  if w < 4294967296 then
    let opc := field w 0 7
    let rd := reg w 7
    let f3 := field w 12 3
    let rs1 := reg w 15
    let rs2 := reg w 20
    let f7 := field w 25 7
    if opc = 0x37 then some (.lui rd (immU w))
    else if opc = 0x17 then some (.auipc rd (immU w))
    else if opc = 0x6f then some (.jal rd (immJ w))
    else if opc = 0x67 then (if f3 = 0 then some (.jalr rd rs1 (immI w)) else none)
    else if opc = 0x63 then
      if f3 = 0 then some (.beq rs1 rs2 (immB w))
      else if f3 = 1 then some (.bne rs1 rs2 (immB w))
      else if f3 = 4 then some (.blt rs1 rs2 (immB w))
      else if f3 = 5 then some (.bge rs1 rs2 (immB w))
      else if f3 = 6 then some (.bltu rs1 rs2 (immB w))
      else if f3 = 7 then some (.bgeu rs1 rs2 (immB w))
      else none
    else if opc = 0x03 then
      if f3 = 0 then some (.lb rd rs1 (immI w))
      else if f3 = 4 then some (.lbu rd rs1 (immI w))
      else if f3 = 5 then some (.lhu rd rs1 (immI w))
      else if f3 = 2 then some (.lw rd rs1 (immI w))
      else if f3 = 3 then some (.ld rd rs1 (immI w))
      else if f3 = 6 then some (.lwu rd rs1 (immI w))
      else if f3 = 1 then some (.lh rd rs1 (immI w))
      else none
    else if opc = 0x23 then
      if f3 = 0 then some (.sb rs1 rs2 (immS w))
      else if f3 = 1 then some (.sh rs1 rs2 (immS w))
      else if f3 = 2 then some (.sw rs1 rs2 (immS w))
      else if f3 = 3 then some (.sd rs1 rs2 (immS w))
      else none
    else if opc = 0x13 then
      if f3 = 0 then some (.addi rd rs1 (immI w))
      else if f3 = 4 then some (.xori rd rs1 (immI w))
      else if f3 = 7 then some (.andi rd rs1 (immI w))
      else if f3 = 3 then some (.sltiu rd rs1 (immI w))
      else if f3 = 6 then some (.ori rd rs1 (immI w))
      else if f3 = 2 then some (.slti rd rs1 (immI w))
      else if f3 = 1 then
        (if field w 26 6 = 0 then some (.slli rd rs1 (BitVec.ofNat 6 (field w 20 6)))
         else if field w 26 6 = 0x12 then some (.bclri rd rs1 (BitVec.ofNat 6 (field w 20 6)))
         else if field w 20 12 = 0x600 then some (.clz rd rs1)
         else none)
      else if f3 = 5 then
        (if field w 26 6 = 0 then some (.srli rd rs1 (BitVec.ofNat 6 (field w 20 6)))
         else if field w 26 6 = 0x10 then some (.srai rd rs1 (BitVec.ofNat 6 (field w 20 6)))
         else if field w 20 12 = 0x6b8 then some (.rev8 rd rs1)
         else none)
      else none
    else if opc = 0x33 then
      if f7 = 0 then
        if f3 = 0 then some (.add rd rs1 rs2)
        else if f3 = 1 then some (.sll rd rs1 rs2)
        else if f3 = 2 then some (.slt rd rs1 rs2)
        else if f3 = 3 then some (.sltu rd rs1 rs2)
        else if f3 = 4 then some (.xor rd rs1 rs2)
        else if f3 = 5 then some (.srl rd rs1 rs2)
        else if f3 = 6 then some (.or rd rs1 rs2)
        else if f3 = 7 then some (.and rd rs1 rs2)
        else none
      else if f7 = 0x20 then (if f3 = 0 then some (.sub rd rs1 rs2) else none)
      else if f7 = 1 then
        if f3 = 0 then some (.mul rd rs1 rs2)
        else if f3 = 3 then some (.mulhu rd rs1 rs2)
        else if f3 = 5 then some (.divu rd rs1 rs2)
        else if f3 = 7 then some (.remu rd rs1 rs2)
        else none
      else if f7 = 0x05 then (if f3 = 7 then some (.maxu rd rs1 rs2) else none)
      else if f7 = 0x04 then
        if f3 = 4 then some (.pack rd rs1 rs2)
        else if f3 = 7 then some (.packh rd rs1 rs2)
        else none
      else if f7 = 0x24 then (if f3 = 5 then some (.bext rd rs1 rs2) else none)
      else if f7 = 0x14 then (if f3 = 1 then some (.bset rd rs1 rs2) else none)
      else none
    else if opc = 0x1b then
      if f3 = 0 then some (.addiw rd rs1 (immI w))
      else if f3 = 5 then
        (if f7 = 0 then some (.srliw rd rs1 (BitVec.ofNat 5 (field w 20 5))) else none)
      else if f3 = 1 then
        (if f7 = 0 then some (.slliw rd rs1 (BitVec.ofNat 5 (field w 20 5))) else none)
      else none
    else if opc = 0x3b then
      if f7 = 0x20 then (if f3 = 0 then some (.subw rd rs1 rs2) else none)
      else none
    else none
  else none

def decodeWord (w : BitVec 32) : Option Instr := decodeNat w.toNat

open Decode in
/-- Decoder for the nine compressed (`Zca`) forms of `zisk_host.zkvm_abort` and
`zisk_host.zkvm_log` (programme plan S34 step 1): a 16-bit parcel `h` (low two bits not `11`)
decodes to the base instruction it expands to. The expansions are the `execute` clauses of
sail-riscv `65ddde80` `model/extensions/C/zca_insts.sail` (`ExecuteAs` of a base instruction) and
the mappings of the pinned ZisK decoder (`transpilers/riscv/src/riscv_decoder.rs:545-655`,
`decode_16`). Encodings Sail calls reserved (`c.addi4spn` with a zero immediate, `c.ldsp` and
`c.jr` with register `x0`), `c.nop` (`c.addi` with `rd = x0`) and every other parcel decode to
`none`. `Machine.execC` gives the effect: the base effect with a 2-byte successor and link.

* `c.addi4spn rd', nzuimm` (`op = 00`, `funct3 = 000`) → `addi rd', x2, nzuimm`
* `c.addi rd, imm` (`01`, `000`, `rd ≠ 0`) → `addi rd, rd, imm`
* `c.li rd, imm` (`01`, `010`) → `addi rd, x0, imm`
* `c.beqz rs1', off` (`01`, `110`) → `beq rs1', x0, off`
* `c.slli rd, shamt` (`10`, `000`) → `slli rd, rd, shamt`
* `c.ldsp rd, off` (`10`, `011`, `rd ≠ 0`) → `ld rd, off(x2)`
* `c.jr rs1` (`10`, `100`, bit 12 `0`, `rs2 = 0`, `rs1 ≠ 0`) → `jalr x0, 0(rs1)`
* `c.add rd, rs2` (`10`, `100`, bit 12 `1`, `rs2 ≠ 0`) → `add rd, rd, rs2`
* `c.sdsp rs2, off` (`10`, `111`) → `sd rs2, off(x2)` -/
def decodeC (h : Nat) : Option Instr :=
  if h < 65536 then
    let op := field h 0 2
    let f3 := field h 13 3
    let rd := reg h 7
    let rs2 := reg h 2
    let rp : Fin 32 := ⟨8 + field h 2 3, by unfold field; omega⟩
    let rs1p : Fin 32 := ⟨8 + field h 7 3, by unfold field; omega⟩
    let imm6 : BitVec 12 := (BitVec.ofNat 6 (field h 12 1 * 32 + field h 2 5)).signExtend 12
    if op = 0 then
      if f3 = 0 then
        let nz := field h 11 2 * 16 + field h 7 4 * 64 + field h 6 1 * 4 + field h 5 1 * 8
        if nz = 0 then none else some (.addi rp 2 (BitVec.ofNat 12 nz))
      else none
    else if op = 1 then
      if f3 = 0 then (if rd.val = 0 then none else some (.addi rd rd imm6))
      else if f3 = 2 then some (.addi rd 0 imm6)
      else if f3 = 6 then
        some (.beq rs1p 0 ((BitVec.ofNat 9 (field h 12 1 * 256 + field h 10 2 * 8 +
          field h 5 2 * 64 + field h 3 2 * 2 + field h 2 1 * 32)).signExtend 13))
      else none
    else if op = 2 then
      if f3 = 0 then some (.slli rd rd (BitVec.ofNat 6 (field h 12 1 * 32 + field h 2 5)))
      else if f3 = 3 then
        (if rd.val = 0 then none
         else some (.ld rd 2 (BitVec.ofNat 12 ((field h 12 1 * 4 + field h 5 2 + field h 2 3 * 8) * 8))))
      else if f3 = 4 then
        if field h 12 1 = 0 then
          (if rs2.val = 0 ∧ rd.val ≠ 0 then some (.jalr 0 rd 0) else none)
        else (if rs2.val ≠ 0 then some (.add rd rd rs2) else none)
      else if f3 = 7 then some (.sd 2 rs2 (BitVec.ofNat 12 ((field h 10 3 + field h 7 3 * 8) * 8)))
      else none
    else none
  else none

/-- Constructor name, used by the decode table check in `ZesuExec.Test.Decode`. -/
def Instr.mnemonic : Instr → String
  | .lui .. => "lui" | .auipc .. => "auipc" | .jal .. => "jal" | .jalr .. => "jalr"
  | .beq .. => "beq" | .bne .. => "bne" | .blt .. => "blt" | .bltu .. => "bltu"
  | .bgeu .. => "bgeu" | .lb .. => "lb" | .lbu .. => "lbu" | .lhu .. => "lhu"
  | .lw .. => "lw" | .ld .. => "ld" | .sb .. => "sb" | .sh .. => "sh" | .sw .. => "sw"
  | .sd .. => "sd" | .addi .. => "addi" | .andi .. => "andi" | .xori .. => "xori"
  | .sltiu .. => "sltiu" | .slli .. => "slli" | .srli .. => "srli" | .add .. => "add"
  | .sub .. => "sub" | .and .. => "and" | .or .. => "or" | .sll .. => "sll"
  | .sltu .. => "sltu" | .mul .. => "mul" | .mulhu .. => "mulhu" | .xor .. => "xor"
  | .addiw .. => "addiw" | .bge .. => "bge" | .lwu .. => "lwu" | .srliw .. => "srliw"
  | .subw .. => "subw" | .lh .. => "lh" | .ori .. => "ori" | .srl .. => "srl"
  | .divu .. => "divu" | .remu .. => "remu" | .slliw .. => "slliw" | .slti .. => "slti"
  | .slt .. => "slt" | .srai .. => "srai" | .rev8 .. => "rev8" | .maxu .. => "maxu"
  | .pack .. => "pack" | .packh .. => "packh" | .bext .. => "bext" | .bset .. => "bset"
  | .bclri .. => "bclri" | .clz .. => "clz"

end ZesuExec
