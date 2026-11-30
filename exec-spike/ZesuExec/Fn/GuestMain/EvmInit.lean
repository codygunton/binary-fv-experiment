import Evm.Prelude
import Evm.Primitives.Gas
import Evm.Primitives.Bytes
import Evm.Primitives.Code
import Evm.Kernel.Scratch
import Evm.Primitives.ChainConfig
import Evm.Primitives.Tx
import Evm.Primitives.Evm
import Evm.Kernel.Environment
import Evm.Evm.Machine
import Evm.Main

/-!
# EVM-Sail's register initialisation, without EVM-Sail's root module

`evmModelInit` is the body of `Evm.Functions.sail_model_init` (`vendor/evm-sail-lean/Evm.lean`),
copied verbatim except its last line, `pure (initialize_registers ())` with
`initialize_registers _ = ()`, written `pure ()`. The root module `Evm` also declares the
simulator's `main`, as does `LeanRV64DExecutable`, so `ZesuExec` cannot import both (as for
`Sail/ModelInit.lean`). `ZesuExec/Test/EvmInitCheck.lean` (its own `lean_lib`, a default target)
proves `evmModelInit = Evm.Functions.sail_model_init ()` by `rfl`.
-/

open Sail
open Sail.ConcurrencyInterfaceV1

namespace Evm

open ConcurrencyInterfaceV1

open Defs
namespace Functions

open option
open ast
open TxType
open TxSignatureScheme
open TrieUpdateSource
open TrieUpdateRelation
open TrieLeafValue
open TrieItemValue
open TrieChange
open StorageTxPopResult
open StorageTxLookup
open StorageBlockIterResult
open StateJournalEntry
open ScratchTrieNode
open RlpResult
open Register
open PrecompileId
open NodeRef
open LogTopics
open LogData
open InputTrieNode
open IndexedTrieSource
open HtrRequestKind
open HaltKind
open FrameStatus
open FrameContinuation
open FatalError
open ExceptionKind
open EnvField
open DeepStackOperation
open CreateKind
open CalldataSlice
open CallKind
open BalIterEntry
open AcctTxPopResult
open AcctBlockIterResult

def _root_.ZesuExec.Fn.GuestMain.evmModelInit : SailM Unit := do
  writeReg scratch_arena ⟨_, ⟨_, EMPTY_SCRATCH_SLICE⟩⟩
  writeReg k_parent_state_root ZERO_HASH
  writeReg k_n_headers 0
  writeReg k_chain_id 1
  writeReg k_execution_profile ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, (((((((((((((DEFAULT_EXECUTION_PROFILE).2).2).2).2).2).2).2).2).2).2).2).2).2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  writeReg k_header { number := 0,
                      timestamp := 0,
                      extra_data := ⟨_, ⟨_, EMPTY_STATELESS_INPUT_SLICE⟩⟩,
                      gas_limit := 0,
                      gas_used := 0,
                      prev_randao := ZERO_WORD,
                      base_fee := ZERO_WORD,
                      blob_gas_used := 0,
                      excess_blob_gas := 0,
                      state_root := ZERO_HASH,
                      receipts_root := ZERO_HASH,
                      logs_bloom := ⟨_, ⟨_, (stateless_input_slice 0 256)⟩⟩,
                      fee_recipient := ZERO_ADDRESS,
                      parent_hash := ZERO_HASH,
                      parent_beacon_block_root := ZERO_HASH,
                      slot_number := 0 }
  writeReg k_tx ⟨_, ({ origin := ZERO_ADDRESS,
                         gas_price := ZERO_WORD,
                         blob_hashes := EMPTY_BLOB_HASHES } : (TxEnvFields 0))⟩
  writeReg k_current_transaction_epoch 0
  writeReg pc 0
  writeReg gas_remaining GAS_ZERO
  writeReg stack_top 0x0000000000000000#64
  writeReg state_gas_remaining GAS_ZERO
  writeReg state_gas_spilled STATE_GAS_SPILL_ZERO
  writeReg frame_refund GAS_REFUND_ZERO
  writeReg frame_status (Running ())
  writeReg message DEFAULT_MESSAGE
  writeReg call_depth 0
  writeReg frame_code ⟨_, ⟨_, ((EMPTY_CODE).2).2⟩⟩
  writeReg calldata EMPTY_CALLDATA
  writeReg returndata ⟨_, ⟨_, EMPTY_OUTPUT_SLICE⟩⟩
  writeReg evm_memory ⟨_, ⟨_, EMPTY_EVM_MEMORY_SLICE⟩⟩
  (pure ())

end Functions
end Evm
