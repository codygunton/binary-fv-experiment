import ZesuExec.Fn.GuestMain.EvmInit
import ZesuExec.Compliance.SailRun
import ZesuExec.Machine

/-!
# `root.guestMain` (`root.guestMain+0x0`): the meaning of a run (plan S35 step 2)

What one run of the guest computes from its input bytes, at the levels `OPEN/top/MEANING.md`
recommends: the execution side is EVM-Sail's (`vendor/evm-sail-lean`, d0e4aabd), the envelope
and the public output are models written here or named as fields of `Params`.

Source (pinned Zesu, `src/`): `zkvm/root.zig` `guestMain` = `runner.runStateless` then
`zkvm_io.write_output(&result.out)`; `stateless/stateless/run.zig` `runStateless`: read the
input, `ssz_decode.decode` (failure: `DEFAULT_FAILED_OUTPUT`), `executor.executeStatelessInput`
(failure: verdict `false`), `ssz_output.serialize(chain_config, new_payload_request, success)`;
`stateless/stateless/ssz_output.zig:471-498`: `OUTPUT_SIZE = 43`, `DEFAULT_FAILED_OUTPUT = 0^43`,
`serialize` = `root(32) ‖ verdict(1) ‖ chain_id(u64 LE) ‖ schema_id(u16 LE)`.

* `resultBytes`, `failedOutput` (model M3, written here): the 43-byte
  `SszStatelessValidationResult` of zkevm@v0.8.4, line for line from `ssz_output.zig:471-498`.
* `sailVerify`, `sailAccepts`: EVM-Sail's stateless pipeline on bytes in EVM-Sail's (older)
  envelope: `sail_model_init`, then `sail_main`'s body (`Evm/Main.lean`) up to and including
  `verify_stateless_payload` (`Evm/Executor/Stateless.lean`), without `write_validation_result`,
  which writes the older envelope's output. `fatal_error` is `throw` (`Evm/Exceptions.lean`), so a
  valid block is exactly a run that ends in `.ok`. The register state is the one EVM-Sail's own
  `main` uses (`Evm.lean`), the host state `Compliance.hostOf` (`Evm.initialHostState` with the
  input bytes).
* `Params`: the models with no EVM-Sail counterpart that are not written yet (`MEANING.md`, M1,
  M2, M12, M15), as named fields, and the accelerator oracle with its agreement hypothesis
  (`MEANING.md` finding 4). No `axiom`: a statement over `Params` holds for every record.
* `expected P inp`: the 43 bytes Zesu must publish for input `inp`.
-/

namespace ZesuExec.Fn.GuestMain
open ZesuExec

/-! ## Model M3: the public output (`ssz_output.zig:471-498`) -/

/-- `OUTPUT_SIZE` (`ssz_output.zig:471`). -/
def outputSize : Nat := 43

/-- The `n` little-endian bytes of `v`. -/
def leBytes (v n : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))

/-- `serialize`: `root ‖ (0x01 | 0x00) ‖ chain_id (u64 LE) ‖ schema_id (u16 LE)`. -/
def resultBytes (root : List Byte) (ok : Bool) (chainId : BitVec 64) (schemaId : BitVec 16) :
    List Byte :=
  root.take 32 ++ [if ok then 1 else 0] ++ leBytes chainId.toNat 8 ++ leBytes schemaId.toNat 2

/-- `DEFAULT_FAILED_OUTPUT = .{0} ** OUTPUT_SIZE` (`ssz_output.zig:478`). -/
def failedOutput : List Byte := List.replicate outputSize 0

/-! ## The execution side: EVM-Sail -/

/-- `sail_main` (`Evm/Main.lean`) after `sail_model_init` (`Evm.lean`; its verbatim copy
`evmModelInit`, `EvmInit.lean`), up to and including `verify_stateless_payload`;
`validation_debug_reset` is `()` and omitted. -/
def sailVerify : Evm.SailM Unit := do
  evmModelInit
  Evm.Functions.scratch_reset ()
  let ⟨_, ⟨_, input_bytes⟩⟩ ← Evm.Functions.stateless_input ()
  let input_ref ← Evm.Functions.decode_stateless_input_ref ⟨_, ⟨_, input_bytes⟩⟩
  Evm.Functions.verify_stateless_payload input_ref

/-- EVM-Sail accepts the stateless input `bytes` (in its envelope): the run ends in `.ok`.
The register state is `main`'s in `Evm.lean`. -/
def sailAccepts (bytes : List Byte) : Bool :=
  match (sailVerify.run (Compliance.hostOf bytes)).run ⟨default, (), default, default, default, default⟩ with
  | .ok _ _ => true
  | .error _ _ => false

/-- EVM-Sail's accelerator oracle, `Evm.Functions.nativeAccelerateBytes`
(`Evm/HostAxioms.lean:1242`, `private`, `@[extern]` `opaque`): every `keccakOfBytes`,
`sha256OfBytes`, `host_ecrecover` and `accelerator_*` goes through it (`callNative`, `:1256`). The
elaborator only names the private constant; it adds no fact about it. -/
elab "evm_native_oracle%" : term =>
  return Lean.mkConst (Lean.mkPrivateNameCore `Evm.HostAxioms `Evm.Functions.nativeAccelerateBytes)

/-- The oracle's type: selector, input bytes, three scalar arguments; `none` is failure. -/
abbrev Oracle := UInt8 → ByteArray → UInt64 → UInt64 → UInt64 → Option ByteArray

def nativeOracle : Oracle := evm_native_oracle%

/-! ## The envelope: fields of `Params` -/

/-- What Zesu's v0.8.4 decoder (`stateless/stateless/ssz.zig`) yields that the output and the
execution side need. -/
structure Decoded where
  /-- The same stateless input in EVM-Sail's envelope (`Evm/Lib/Ssz/StatelessInput.lean:79-85`,
  `:169`): fixed body of 4 offsets, the chain config a container with fork activation. -/
  sailInput : List Byte
  /-- The SSZ bytes of `new_payload_request` in the v0.8.4 input. -/
  request : List Byte
  /-- `chain_config.chain_id` (`ssz.zig:155-162`). -/
  chainId : BitVec 64
  /-- `chain_config.schema_id` (`ssz.zig:155-162`). -/
  schemaId : BitVec 16

/-- The models that have no EVM-Sail counterpart and are not written yet (`MEANING.md`), and the
oracle hypothesis. Each field is a named, unimplemented model; a theorem over `Params` holds for
every choice of them that meets the hypothesis fields. -/
structure Params where
  /-- M1: the zkevm@v0.8.4 input envelope (`ssz.zig`): `none` exactly when `ssz_decode.decode`
  fails; otherwise the decoded fields, with `sailInput` the same input in EVM-Sail's envelope. -/
  decode : List Byte → Option Decoded
  /-- M2: the EIP-7495/7916 progressive `hash_tree_root` of an `SszNewPayloadRequest`
  (`ssz_output.zig`, `newPayloadRequestRoot`), 32 bytes. -/
  requestRoot : List Byte → List Byte
  /-- M12: the EIP-7934 block RLP size limit holds for the payload
  (`stateless/executor/block_rlp_size.zig`); EVM-Sail has no such check (`MEANING.md` finding 6). -/
  blockSizeOk : Decoded → Bool
  /-- M15: the run of `guestMain` on this input fits ZisK's heap and stack (resource model). -/
  fits : List Byte → Prop
  /-- M4, M5, M6 and the precompiles: the accelerators (keccak-256 selector 0, SHA-256 selector
  1, secp256k1 recovery selector 18, the precompiles selectors 2-17) as Zesu computes them. -/
  accel : Oracle
  /-- Hypothesis (`MEANING.md` finding 4): EVM-Sail's oracle computes the accelerators. -/
  oracle : ∀ sel inp a b c, nativeOracle sel inp a b c = accel sel inp a b c

/-- The record exists: the fields are not contradictory. -/
theorem params_nonempty : Nonempty Params :=
  ⟨{ decode := fun _ => none, requestRoot := fun _ => [], blockSizeOk := fun _ => true,
     fits := fun _ => True, accel := nativeOracle, oracle := fun _ _ _ _ _ => rfl }⟩

/-! ## The relation -/

/-- The verdict for decoded input `d`: EVM-Sail accepts it and the EIP-7934 limit holds. -/
def verdict (P : Params) (d : Decoded) : Bool := sailAccepts d.sailInput && P.blockSizeOk d

/-- The 43 bytes Zesu must publish for input `inp` (`run.zig`, `runStateless`): the default
failed output when decoding fails, else `serialize` of the request root, the verdict, the chain
id and the schema id. -/
def expected (P : Params) (inp : List Byte) : List Byte :=
  match P.decode inp with
  | none => failedOutput
  | some d => resultBytes (P.requestRoot d.request) (verdict P d) d.chainId d.schemaId

end ZesuExec.Fn.GuestMain
