import ZesuExec.Decode

/-!
# Program image and the concrete step

`Image` holds the `.text` words of the functions in scope and the `.rodata` byte ranges they
read. `step` fetches from the image, decodes with `decodeNat` and executes one of the 55 forms.
-/

namespace ZesuExec

/-- 32-bit instruction words starting at `base`. -/
structure Seg where
  base : Nat
  words : List Nat

/-- Read-only bytes starting at `base`. -/
structure RoSeg where
  base : Nat
  bytes : List Nat

structure Image where
  text : List Seg
  rodata : List RoSeg

def Seg.word? (s : Seg) (pc : Nat) : Option Nat :=
  if s.base ≤ pc ∧ (pc - s.base) % 4 = 0 then s.words[(pc - s.base) / 4]? else none

def RoSeg.byte? (s : RoSeg) (a : Nat) : Option Nat :=
  if s.base ≤ a then s.bytes[a - s.base]? else none

/-- Needs `(pc - base) % 4 = 0` for the segment that holds `pc`. -/
def Image.word? (img : Image) (pc : Nat) : Option Nat := img.text.findSome? (·.word? pc)

def Image.rodataByte? (img : Image) (a : Nat) : Option Nat := img.rodata.findSome? (·.byte? a)

/-- Byte `a` of a segment: byte `(a - base) % 4` (little-endian) of the word that holds it. -/
def Seg.byte? (s : Seg) (a : Nat) : Option Nat :=
  if s.base ≤ a then s.words[(a - s.base) / 4]?.map (· / 256 ^ ((a - s.base) % 4) % 256) else none

/-- Byte `a` of the image's code, from the first segment that holds it. -/
def Image.textByte? (img : Image) (a : Nat) : Option Nat := img.text.findSome? (·.byte? a)

/-- The 16-bit parcel at `pc` (little-endian), when the image holds both bytes. -/
def Image.half? (img : Image) (pc : Nat) : Option Nat :=
  match img.textByte? pc, img.textByte? (pc + 1) with
  | some b0, some b1 => some (b0 + 256 * b1)
  | _, _ => none

/-- The bytes Sail's `fetch` reads for a compressed instruction at a 2-aligned `pc` are present:
`pc .. pc+3` when `pc` is 4-aligned (one 4-byte read, `Ziccif`), else `pc`, `pc+1`. -/
def Image.fetchable (img : Image) (pc : Nat) : Bool :=
  (img.half? pc).isSome && (pc % 4 != 0 || (img.half? (pc + 2)).isSome)

namespace Machine

/-- Sign-extend a `w`-bit immediate to 64 bits. -/
abbrev sx {w : Nat} (x : BitVec w) : Word := x.signExtend 64

/-- Control transfer: the target must be a multiple of 4. -/
def jumpTo (m : Machine) (t : Word) : Option Machine :=
  if t.toNat % 4 = 0 then some { m with pc := t } else none

def advance (m : Machine) : Machine := { m with pc := m.pc + 4 }

def branch (m : Machine) (c : Bool) (imm : BitVec 13) : Option Machine :=
  if c then m.jumpTo (m.pc + sx imm) else some m.advance

def loadInto (m : Machine) (rd rs1 : Fin 32) (imm : BitVec 12) (n : Nat) (f : Word → Word) :
    Option Machine :=
  (m.load (m.reg rs1 + sx imm) n).map fun v => (m.setReg rd (f v)).advance

def storeFrom (m : Machine) (rs1 rs2 : Fin 32) (imm : BitVec 12) (n : Nat) : Option Machine :=
  (m.store (m.reg rs1 + sx imm) n (m.reg rs2)).map Machine.advance

def writeReg (m : Machine) (rd : Fin 32) (v : Word) : Option Machine := some (m.setReg rd v).advance

/-- `rev8`: byte `j` of the result is byte `7 - j` of `x`. -/
def rev8 (x : Word) : Word :=
  (x >>> 56) ||| ((x >>> 40) &&& 0xff00) ||| ((x >>> 24) &&& 0xff0000) |||
  ((x >>> 8) &&& 0xff000000) ||| ((x <<< 8) &&& 0xff00000000) |||
  ((x <<< 24) &&& 0xff0000000000) ||| ((x <<< 40) &&& 0xff000000000000) ||| (x <<< 56)

/-- Effect of one decoded instruction. -/
def exec (m : Machine) : Instr → Option Machine
  | .lui rd imm => m.writeReg rd (sx (imm ++ (0 : BitVec 12)))
  | .auipc rd imm => m.writeReg rd (m.pc + sx (imm ++ (0 : BitVec 12)))
  | .jal rd imm => ((m.setReg rd (m.pc + 4)).jumpTo (m.pc + sx imm))
  | .jalr rd rs1 imm =>
    (m.setReg rd (m.pc + 4)).jumpTo ((m.reg rs1 + sx imm) &&& ~~~(1 : Word))
  | .beq rs1 rs2 imm => m.branch (m.reg rs1 == m.reg rs2) imm
  | .bne rs1 rs2 imm => m.branch (m.reg rs1 != m.reg rs2) imm
  | .blt rs1 rs2 imm => m.branch ((m.reg rs1).slt (m.reg rs2)) imm
  | .bltu rs1 rs2 imm => m.branch ((m.reg rs1).ult (m.reg rs2)) imm
  | .bgeu rs1 rs2 imm => m.branch (!(m.reg rs1).ult (m.reg rs2)) imm
  | .lb rd rs1 imm => m.loadInto rd rs1 imm 1 fun v => (v.truncate 8).signExtend 64
  | .lbu rd rs1 imm => m.loadInto rd rs1 imm 1 id
  | .lhu rd rs1 imm => m.loadInto rd rs1 imm 2 id
  | .lw rd rs1 imm => m.loadInto rd rs1 imm 4 fun v => (v.truncate 32).signExtend 64
  | .ld rd rs1 imm => m.loadInto rd rs1 imm 8 id
  | .sb rs1 rs2 imm => m.storeFrom rs1 rs2 imm 1
  | .sh rs1 rs2 imm => m.storeFrom rs1 rs2 imm 2
  | .sw rs1 rs2 imm => m.storeFrom rs1 rs2 imm 4
  | .sd rs1 rs2 imm => m.storeFrom rs1 rs2 imm 8
  | .addi rd rs1 imm => m.writeReg rd (m.reg rs1 + sx imm)
  | .andi rd rs1 imm => m.writeReg rd (m.reg rs1 &&& sx imm)
  | .xori rd rs1 imm => m.writeReg rd (m.reg rs1 ^^^ sx imm)
  | .sltiu rd rs1 imm => m.writeReg rd (if (m.reg rs1).ult (sx imm) then 1 else 0)
  | .slli rd rs1 sh => m.writeReg rd (m.reg rs1 <<< sh.toNat)
  | .srli rd rs1 sh => m.writeReg rd (m.reg rs1 >>> sh.toNat)
  | .add rd rs1 rs2 => m.writeReg rd (m.reg rs1 + m.reg rs2)
  | .sub rd rs1 rs2 => m.writeReg rd (m.reg rs1 - m.reg rs2)
  | .and rd rs1 rs2 => m.writeReg rd (m.reg rs1 &&& m.reg rs2)
  | .or rd rs1 rs2 => m.writeReg rd (m.reg rs1 ||| m.reg rs2)
  | .sll rd rs1 rs2 => m.writeReg rd (m.reg rs1 <<< ((m.reg rs2).toNat % 64))
  | .sltu rd rs1 rs2 => m.writeReg rd (if (m.reg rs1).ult (m.reg rs2) then 1 else 0)
  | .mul rd rs1 rs2 => m.writeReg rd (m.reg rs1 * m.reg rs2)
  | .mulhu rd rs1 rs2 =>
    m.writeReg rd (BitVec.ofNat 64 ((m.reg rs1).toNat * (m.reg rs2).toNat / 2 ^ 64))
  | .xor rd rs1 rs2 => m.writeReg rd (m.reg rs1 ^^^ m.reg rs2)
  | .addiw rd rs1 imm => m.writeReg rd (((m.reg rs1 + sx imm).setWidth 32).signExtend 64)
  | .bge rs1 rs2 imm => m.branch (!(m.reg rs1).slt (m.reg rs2)) imm
  | .lwu rd rs1 imm => m.loadInto rd rs1 imm 4 id
  | .srliw rd rs1 sh => m.writeReg rd (((m.reg rs1).setWidth 32 >>> sh.toNat).signExtend 64)
  | .subw rd rs1 rs2 =>
    m.writeReg rd (((m.reg rs1).setWidth 32 - (m.reg rs2).setWidth 32).signExtend 64)
  | .lh rd rs1 imm => m.loadInto rd rs1 imm 2 fun v => (v.truncate 16).signExtend 64
  | .ori rd rs1 imm => m.writeReg rd (m.reg rs1 ||| sx imm)
  | .srl rd rs1 rs2 => m.writeReg rd (m.reg rs1 >>> ((m.reg rs2).toNat % 64))
  | .divu rd rs1 rs2 =>
    m.writeReg rd (if m.reg rs2 = 0 then -1 else m.reg rs1 / m.reg rs2)
  | .remu rd rs1 rs2 => m.writeReg rd (m.reg rs1 % m.reg rs2)
  | .slliw rd rs1 sh => m.writeReg rd (((m.reg rs1).setWidth 32 <<< sh.toNat).signExtend 64)
  | .slti rd rs1 imm => m.writeReg rd (if (m.reg rs1).slt (sx imm) then 1 else 0)
  | .slt rd rs1 rs2 => m.writeReg rd (if (m.reg rs1).slt (m.reg rs2) then 1 else 0)
  | .srai rd rs1 sh => m.writeReg rd ((m.reg rs1).sshiftRight sh.toNat)
  | .rev8 rd rs1 => m.writeReg rd (rev8 (m.reg rs1))
  | .maxu rd rs1 rs2 =>
    m.writeReg rd (if (m.reg rs2).ult (m.reg rs1) then m.reg rs1 else m.reg rs2)
  | .pack rd rs1 rs2 => m.writeReg rd ((m.reg rs1 &&& 0xffffffff) ||| (m.reg rs2 <<< 32))
  | .packh rd rs1 rs2 =>
    m.writeReg rd ((m.reg rs1 &&& 0xff) ||| ((m.reg rs2 &&& 0xff) <<< 8))
  | .bext rd rs1 rs2 =>
    m.writeReg rd (if m.reg rs1 &&& ((1 : Word) <<< ((m.reg rs2).toNat % 64)) = 0 then 0 else 1)
  | .bset rd rs1 rs2 => m.writeReg rd (m.reg rs1 ||| ((1 : Word) <<< ((m.reg rs2).toNat % 64)))
  | .bclri rd rs1 sh => m.writeReg rd (m.reg rs1 &&& ~~~((1 : Word) <<< sh.toNat))
  | .clz rd rs1 => m.writeReg rd (m.reg rs1).clz

/-- The successor of a 2-byte instruction. -/
def advance2 (m : Machine) : Machine := { m with pc := m.pc + 2 }

/-- Effect of a compressed instruction, given the base instruction it expands to (`decodeC`): the
base effect with the successor `pc + 2` and link `pc + 2` (sail-riscv `step.sail`'s `F_RVC` arm
writes `nextPC = PC + 2` before `execute`; ZisK transpiles with `inst_size = 2`,
`riscv2zisk_context.rs:319-386`). Only the expansions `decodeC` produces have an effect; any other
base instruction is `none`. A jump target must be 4-aligned, as in `exec`. -/
def execC (m : Machine) : Instr → Option Machine
  | .addi rd rs1 imm => some (m.setReg rd (m.reg rs1 + sx imm)).advance2
  | .slli rd rs1 sh => some (m.setReg rd (m.reg rs1 <<< sh.toNat)).advance2
  | .add rd rs1 rs2 => some (m.setReg rd (m.reg rs1 + m.reg rs2)).advance2
  | .ld rd rs1 imm => (m.load (m.reg rs1 + sx imm) 8).map fun v => (m.setReg rd v).advance2
  | .sd rs1 rs2 imm => (m.store (m.reg rs1 + sx imm) 8 (m.reg rs2)).map Machine.advance2
  | .beq rs1 rs2 imm =>
    if m.reg rs1 == m.reg rs2 then m.jumpTo (m.pc + sx imm) else some m.advance2
  | .jalr rd rs1 imm =>
    (m.setReg rd (m.pc + 2)).jumpTo ((m.reg rs1 + sx imm) &&& ~~~(1 : Word))
  | _ => none

end Machine

/-- Fetch (inside `.text`, 4-aligned), decode, execute. -/
def step (img : Image) (m : Machine) : Option Machine :=
  if Layout.textLo ≤ m.pc.toNat ∧ m.pc.toNat < Layout.textHi ∧ m.pc.toNat % 4 = 0 then
    match img.word? m.pc.toNat with
    | some w => match decodeNat w with
      | some i => m.exec i
      | none => none
    | none => none
  else none

/-- A compressed instruction (programme plan S34 step 1): fetch the 16-bit parcel at a 2-aligned
`pc` inside `.text` (Sail's `fetch` with `Zca` enabled; `Image.fetchable`: the bytes the fetch
reads are present; the first and last word of `.text` excluded, where no compressed code is), expand
it (`decodeC`) and execute it (`Machine.execC`). Disjoint from `step`, whose words have low bits
`11` (`decodeC` is `none` there). -/
def stepC (img : Image) (m : Machine) : Option Machine :=
  if Layout.textLo + 4 ≤ m.pc.toNat ∧ m.pc.toNat + 4 ≤ Layout.textHi ∧ m.pc.toNat % 2 = 0 ∧
      img.fetchable m.pc.toNat = true then
    match img.half? m.pc.toNat with
    | some h => match decodeC h with
      | some i => m.execC i
      | none => none
    | none => none
  else none

end ZesuExec
