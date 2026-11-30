import ZesuExec.Image.Gen
import ZesuExec.Image.Expected
import ZesuExec.Image.Names

/-!
Every emitted word decodes, and to the constructor `llvm-objdump -M no-aliases` names.
The exceptions are `csrrs` and `csrrsi` (`memcpy`, `memmove`, `memset`, `zkvm_sha256`, `_start`):
they must not decode, because `step` never executes them; `next` substitutes `ziskMemcpy` at
`Layout.memcpyEntry` and a registry service step (`ZesuExec.svc`) elsewhere. `_start` also holds
`ecall` (the exit: the machine has no step there, `ziskExit` is its output) and `unimp`
(`csrrw x0, cycle, x0` after the final self-loop, never reached); neither decodes. A word of a
function with compressed code (`zkvm_abort`) carries the mnemonic of the instruction that starts
at it, `""` when none does; a compressed one (`c.*`) does not decode as a word.

The check is split in two linear passes (a per-entry `zesuImage.word?` lookup is quadratic in the
segment length and exceeds the kernel's budget once `decodeTxFields` is in the image): the
`(pc, word)` pairs of the table are exactly those of the image's segments, in order, and every
table word decodes to the table's mnemonic.

`decode_ctable` checks the instructions of the functions with compressed code one by one: each
compressed parcel is the image's parcel at its address and `decodeC` expands it to the base
instruction the compressed mnemonic names; each 4-byte instruction is the image's 32 bits at its
address (which may be `≡ 2 mod 4`) and passes `mnemonicAgrees`.
-/

namespace ZesuExec.Test

/-- The `(pc, word)` pairs of an image's code segments, in segment order. -/
def pairsOf (img : Image) : List (Nat × Nat) :=
  img.text.flatMap fun s => ((List.range s.words.length).zip s.words).map fun (i, w) => (s.base + 4 * i, w)

def mnemonicAgrees : Nat × Nat × String → Bool
  | (_, w, mn) =>
    match decodeNat w with
    | some i => i.mnemonic == mn
    | none => mn == "csrrs" || mn == "csrrsi" || mn == "ecall" || mn == "unimp" ||
      mn.startsWith "c." || mn == ""

-- The table grew to 23,706 entries (S28: the `sort.block.block` copies `__anon_10553` and
-- `__anon_9057` and their callees): the elaborator's recursion limit, not the kernel, stops
-- `decide +kernel` here; both checks evaluate to `true` (`#eval`).
set_option maxRecDepth 100000 in
theorem table_pairs : Expected.table.map (fun e => (e.1, e.2.1)) = pairsOf zesuImage := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem decode_table : Expected.table.all mnemonicAgrees = true := by decide +kernel

theorem decode_table_size : Expected.table.length = 23804 := by decide +kernel

/-- The base instruction of each compressed mnemonic `decodeC` covers (sail-riscv
`zca_insts.sail`'s `ExecuteAs`). -/
def cBase : String → Option String
  | "c.addi" | "c.addi4spn" | "c.li" => some "addi"
  | "c.beqz" => some "beq"
  | "c.slli" => some "slli"
  | "c.ldsp" => some "ld"
  | "c.jr" => some "jalr"
  | "c.add" => some "add"
  | "c.sdsp" => some "sd"
  | _ => none

def cAgrees : Nat × Nat × String → Bool
  | (pc, enc, mn) =>
    if enc < 65536 && enc % 4 != 3 then
      zesuImage.half? pc == some enc &&
        match decodeC enc, cBase mn with
        | some i, some b => i.mnemonic == b
        | _, _ => false
    else
      zesuImage.half? pc == some (enc % 65536) && zesuImage.half? (pc + 2) == some (enc / 65536) &&
        mnemonicAgrees (pc, enc, mn)

theorem decode_ctable : Expected.ctable.all cAgrees = true := by decide +kernel

theorem decode_ctable_size : Expected.ctable.length = 8 := by decide +kernel

/-- Words of the forms added in S12 and S12b, taken from functions outside the image (address,
word, mnemonic as `llvm-objdump -M no-aliases` prints them). -/
def s12Samples : List (Nat × Nat × String) :=
  [(addr% journal.JournalInner.loadAccountMutOptionalCode__anon_3183 + 0x308, 0x00a64633, "xor"), (addr% main.WitnessDatabase.codeByHash + 0xec, 0xfff38e9b, "addiw"),
   (addr% main.WitnessDatabase.codeByHash + 0xfc, 0x020f5c63, "bge"), (addr% journal.JournalInner.loadAccountMutOptionalCode__anon_3183 + 0x2e4, 0x01096603, "lwu"),
   (addr% rlp_encode.encodeU128 + 0x50, 0x0186d39b, "srliw"), (addr% journal.JournalInner.loadAccountMutOptionalCode__anon_3183 + 0xadc, 0x40c5053b, "subw"),
   (addr% builder.buildNode__anon_4877 + 0x344, 0xf7e41703, "lh"), (addr% rlp_encode.encodeBytes + 0xf4, 0x080a6693, "ori"),
   (addr% mainnet_builder.executeIterative + 0x1dd8, 0x0186d6b3, "srl"), (addr% mainnet_builder.ExecuteEvm.execute__anon_3724 + 0x5590, 0x02b555b3, "divu"),
   (addr% transition.BaTracker.computeHash__anon_5051 + 0x7114, 0x0219f533, "remu"), (addr% transition.transitionWithContext__anon_2321 + 0x1248, 0x002d149b, "slliw"),
   (addr% transition.transitionWithContext__anon_2321 + 0x62e8, 0x000da513, "slti"), (addr% mainnet_builder.ExecuteEvm.execute__anon_3724 + 0x554c, 0x01702633, "slt"),
   (addr% mainnet_builder.ExecuteEvm.execute__anon_3724 + 0x3704, 0x43f6d693, "srai"), (addr% main.executeBlockStateless + 0x1674, 0x438a5913, "srai"),
   (addr% zkvm_secp256k1_ecrecover + 0x41c, 0x6b86d593, "rev8"), (addr% zkvm_secp256k1_ecrecover + 0x424, 0x6b875813, "rev8"),
   (addr% write_output + 0x48, 0x0ac7f633, "maxu"), (addr% ziskos.zisklib.lib.secp256k1.glv.glv_scalar_mul_secp256k1 + 0x514, 0x0bea78b3, "maxu"),
   (addr% zkvm_secp256k1_ecrecover + 0x39c, 0x094ac933, "pack"), (addr% zkvm_secp256k1_ecrecover + 0x3a0, 0x096bcfb3, "pack"),
   (addr% write_output + 0x120, 0x0862f2b3, "packh"), (addr% zkvm_secp256k1_ecrecover + 0xbc, 0x0858f0b3, "packh"),
   (addr% zkvm_bls12_map_fp_to_g1 + 0xe64, 0x49465633, "bext"), (addr% ziskos.zisklib.lib.bls12_381.twist.scalar_mul_twist_bls12_381 + 0x1c4, 0x4956d6b3, "bext"),
   (addr% zkvm_bls12_map_fp_to_g1 + 0xe84, 0x29461633, "bset"), (addr% zkvm_bls12_map_fp_to_g1 + 0xf90, 0x294014b3, "bset"),
   (addr% zkvm_ripemd160 + 0x84, 0x4bf51a93, "bclri"), (addr% ziskos.zisklib.lib.secp256k1.field.sqrt_fp_secp256k1 + 0x58, 0x4a079793, "bclri"),
   (addr% compiler_builtins.int.specialized_div_rem.u128_div_rem + 0x4, 0x60069793, "clz"), (addr% compiler_builtins.int.specialized_div_rem.u128_div_rem + 0x10, 0x60061f13, "clz")]

theorem decode_s12_samples : s12Samples.all mnemonicAgrees = true := by decide +kernel

end ZesuExec.Test
