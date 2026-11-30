# S35 step 1: meaning inventory of the target set

Tier 2, no Lean edits. Branch `s35` from `exec-spike` 039f2729. EVM-Sail is the vendored
`vendor/evm-sail-lean` (EVM-Sail d0e4aabd, LOG.md S6). Paths of Sail files below are relative to
`vendor/evm-sail-lean/` (so `Evm/Evm/Execute.lean` is `P/vendor/evm-sail-lean/Evm/Evm/Execute.lean`).
Zig paths are relative to the pinned source `src/` (`/home/cody/zesislar/_build/p0c-zesu-source`).

## How the 36 files were derived

From `map/map.json`, `functions[]` with `set == "target"` (222 functions, 207,134 instructions,
10,489 cut points). For each function, the `src.file` of the block that starts at its entry
address. That gives 35 Zig files plus one group whose entry block has `src: null`: the 29
functions with no Zig source (ZisK runtime in Rust, `memcpy`/`memmove`/`memset`, compiler-rt,
`_start`). That group is the 36th "file" below. Blocks inlined from 33 more files (`ssz.zig`,
`run.zig`, the opcode files, `bal.zig`, …) belong to their host functions. The appendix lists
them because the `guestMain` relation depends on what they compute.

Meaning levels follow revision 3: `spec-sail` means there is (or will be) a compliance theorem
against an EVM-Sail definition. `model` means a Lean model that we write and that then needs
review. `machine-only` means a specification tied to no model, with the reason stated.

## Findings that shape steps 2 and 3

1. **EVM-Sail does have block-level definitions, so the S35 contingency does not apply to
   execution.** `execute_block_body` (`Evm/Executor/Block.lean:475`) executes a block body.
   `validate_executed_block` and `verify_stateless_payload` (`Evm/Executor/Stateless.lean`)
   validate it and run the whole stateless pipeline. `sail_main` (`Evm/Main.lean`) is the guest
   entry point. `main_of_sail_main` (`Evm/Specialization.lean:252`) fixes the run: the
   environment is `{ initialHostState with inputBytes := input }`, a successful run has
   `.ok (_, H)` and its result is `H.publicOutput`, and a failed run has `.error`.
2. **The envelope differs between the two programs.** The vendored EVM-Sail implements an
   older zkevm envelope than the pinned Zesu, which implements zkevm@v0.8.4:

   | | EVM-Sail d0e4aabd | Zesu (pin) |
   |---|---|---|
   | Input fixed body | 16 bytes, 4 offsets: payload request, witness, `SszChainConfig`, public keys (`Evm/Lib/Ssz/StatelessInput.lean:79-85,169`) | 20 bytes `[4+4+8+4]`, `chain_id` inline (`stateless/stateless/ssz.zig:7`) |
   | Chain config | Variable container with fork activation (`decode_chain_config`, `:1379`) | `chain_id` u64 plus the schema byte (`ssz.zig:155-162`) |
   | Output | `root ‖ verdict ‖ 0x25 00 00 00 ‖ chain config, echoed` (`commit_validation_result`, `Evm/Executor/Result.lean`) | 43 fixed bytes, `root ‖ verdict ‖ chain_id ‖ schema_id` (`ssz_output.zig:1-12,471-496`) |
   | Request root | Stable merkleization, `htr_new_payload_request` (`Evm/Lib/Htr.lean:1215`), with no progressive types anywhere | EIP-7495/7916 progressive `hash_tree_root` (`ssz_output.zig`) |

   As a result, `sail_main` cannot be the right-hand side of `ZesuCorrect` as it stands. Two
   ways forward. (a) Re-vendor an EVM-Sail revision that targets zkevm@v0.8.4, if one exists;
   this file does not check that. (b) State the relation with the envelope as models (M1-M3
   below) and the execution part as EVM-Sail definitions: `index_execution_witness`,
   `validate_execution_payload`, `execute_block_body`, `validate_executed_block`. Decided
   (rule 23, `DECISIONS.md` D-S35.1): (b). Steps 2 to 4 state the execution side over
   `verify_stateless_payload` (which calls the four) and the envelope as models.
3. **Failure output is not in the Lean model.** `fatal_error` is `throw Error.Exit`
   (`Evm/Exceptions.lean`). The comment in `Evm/Main.lean` says the C host publishes the
   invalid result, but the Lean model writes nothing. Zesu writes `DEFAULT_FAILED_OUTPUT` (43
   zero bytes) when decoding fails (`run.zig`), and `root ‖ 0 ‖ chain_id ‖ schema_id` when
   execution fails. The failure clause of the relation therefore has to be a model (M3).
4. **Cryptography is uninterpreted in EVM-Sail.** `keccakOfBytes`, `sha256OfBytes` and
   `host_ecrecover` (`Evm/HostAxioms.lean:1262,1267,1767`), and every `accelerator_*`, go through
   `callNative` over `@[extern] private opaque nativeAccelerateBytes` (`:1242`). So no theorem
   can say "Zesu's keccak equals Sail's keccak". `ZesuCorrect` needs a hypothesis on the
   oracle: for each selector, `nativeAccelerateBytes` agrees with M4/M5/M6. Step 3 must reach
   private names (`_private.Evm.HostAxioms.0.…`), or the relation must be stated over a
   parameter that replaces the oracle. This is a hypothesis, not an `axiom`, so rule 2 holds.
5. **EVM-Sail's world state is a concrete host.** It is `HostState` (`Evm/HostAxioms.lean:1103`:
   association lists for accounts, storage, warm sets, journal, logs, BAL records, code DB and
   node DB), threaded by `Evm.SailM := StateT HostState …` (`:1182`). The extensional reference
   semantics is `Evm.Contracts.referenceWorldStateContract` (`:736`). Zesu's journal, hash maps,
   witness DB and BAL tracker relate to it only through an abstraction function (M7), which is
   the largest trusted model.
6. **Zesu computes some things that have no EVM-Sail counterpart.**
   - The EIP-7934 block RLP size limit (`stateless/executor/block_rlp_size.zig`). `grep 7934`
     finds nothing in EVM-Sail.
   - The block access list. Zesu builds the BAL from execution, encodes it, hashes it and
     compares (`transition.zig:1274`, `bal.zig:334`). Sail checks the BAL bytes from the
     payload against its host recorder, event by event (`validate_block_access_list`,
     `Evm/Executor/BlockAccessList.lean`). The two are the same check only through a
     canonical-BAL model (M11).
   - The state-root and trie algorithms are structurally different. Zesu updates nodes in place
     against a node index (`mpt/main.zig`). Sail rebuilds over an ordered pull cursor
     (`compute_state_root`, `Evm/Lib/StateTrie.lean:66`; `Evm/Lib/Mpt/Updates.lean`). No
     function-by-function correspondence exists, so both need a pure MPT model (M9) as the
     common target.

## The 36 files

Columns: functions / instructions / cut points (from `map.json`). Sail locations are relative
to `vendor/evm-sail-lean/`.

| # | File | Fns / instr / cuts | What its functions compute | EVM-Sail definition (file) | Level | Reason |
|---|---|---|---|---|---|---|
| 1 | `zkvm/root.zig` | 3 / 5,539 / 257 | `guestMain`: reads input, decodes SSZ (inlined `run.zig`, `ssz.zig`), runs `executeBlockStateless`, serializes the 43-byte result and writes it. `main` is the C-ABI wrapper (0/1 in `a0`). `root.panic` logs and aborts. | `sail_main` (`Evm/Main.lean`) and `verify_stateless_payload` (`Evm/Executor/Stateless.lean`), up to the envelope (finding 2). `panic`: none. | `guestMain`, `main`: spec-sail for execution plus model for the envelope (M1-M3). `panic`: machine-only. | The top relation. `panic` ends in `zkvm_abort` and produces no output. |
| 2 | `stateless/executor/main.zig` | 2 / 12,439 / 552 | `executeBlockStateless`: builds the witness DB, decodes txs (inlined `tx_decode.zig`), validates the header (inlined `block_validation.zig`), checks the EIP-7934 size, runs `transitionWithContext`, recomputes the post-state root with `batchUpdateIndexed`, the tx/withdrawal/receipt roots with `trieRoot`, and the requests hash; validates the BAL. `buildAccessedEntries.lt` is a sort order. | `index_execution_witness` (`Evm/Lib/Ssz/StatelessInput.lean`), `validate_execution_payload`, `transaction_trie_root`, `withdrawals_trie_root` (`Evm/Executor/Payload.lean`), `execute_block_body` (`Evm/Executor/Block.lean`), `validate_executed_block` (`Evm/Executor/Stateless.lean`). EIP-7934: none. | `executeBlockStateless`: spec-sail, with M9, M11, M12 inside. `lt`: machine-only (already so). | It is the block-level function. The size limit and BAL hashing have no Sail counterpart. |
| 3 | `stateless/executor/transition.zig` | 5 / 34,147 / 1,964 | `transitionWithContext`: per block, runs system calls, then for each tx: signature recovery, validity, `ExecuteEvm.execute`, receipts, bloom; then withdrawals and the requests (deposits, EIP-7002/7251/8282); tracks the BAL. `extractPostState`: the post-block account and storage delta. `BaTracker.detectAndRecord`: records BAL events per tx. `BaTracker.computeHash`: canonical BAL → RLP → keccak. `computeHash.lessThan`: address order. | `execute_block_body`, `run_block_start_system_calls`, `execute_block_transactions`, `apply_withdrawals`, `apply_block_end_state` (`Evm/Executor/Block.lean`); `process_transaction` (`Evm/Evm/Transaction.lean:1739`); `tx_auth_valid` (`Evm/Lib/Tx.lean`); `receipt_store_root`, `block_logs_bloom_matches` (`Evm/Executor/Receipts.lean`); `validate_execution_requests` (`Evm/Executor/SystemCalls.lean`); `k_tx_merge` (`Evm/Kernel/Lifecycle.lean`) for the post state; `bal_account_touch`, `bal_storage_change`, …, `bal_prepare_iter` (`Evm/HostAxioms.lean`). BAL hash: none; the nearest is `validate_block_access_list` (`Evm/Executor/BlockAccessList.lean`). | `transitionWithContext`, `extractPostState`, `detectAndRecord`: spec-sail through M7. `computeHash`: model (M11). `lessThan`: model (exists, `Fn/BaLessThan`). | Sail's block body matches the transition. The BAL is validated by a different method (finding 6). |
| 4 | `stateless/executor/system_calls.zig` | 2 / 714 / 32 | `runSystemCall`: fire-and-forget pre-block call (EIP-4788 beacon root, EIP-2935 history). `runSystemCallCapture`: post-block checked call that returns its output (requests). | `system_call`, `system_call_checked`, `enter_system_call_frame` (`Evm/Executor/SystemCalls.lean`) | spec-sail (through M7) | Direct counterparts exist. |
| 5 | `stateless/executor/output.zig` | 2 / 582 / 20 | `computeStorageRootScratch`: storage root of one account from its non-zero slots, built from scratch. `encodeAccountRlp`: `rlp([nonce, balance, storage_root, code_hash])`. | `next_storage_trie_update`, `encode_storage_value`, `encode_state_account` (`Evm/Lib/Mpt/Updates.lean`), used inside `compute_state_root` (`Evm/Lib/StateTrie.lean`) | `computeStorageRootScratch`: model (M9). `encodeAccountRlp`: model (M10), linked to `encode_state_account`. | Sail computes storage roots only inside its own pull algorithm. `encodeAccountRlp` is pure RLP. |
| 6 | `stateless/executor/rlp_encode.zig` | 4 / 806 / 32 | RLP encoding of a byte string, a list of encoded items, and minimal big-endian u128/u256. | `rlp_write_string_prefix`, `rlp_write_list_prefix`, `rlp_write_uint_word`, `rlp_string_size`, `rlp_list_size` (`Evm/Lib/Rlp/Encoding.lean`) | model (M10) | Sail's encoders are size-then-write procedures over the scratch arena. A pure encoder is the shared target, with one bridging lemma to the Sail writers. |
| 7 | `stateless/executor/scratch_arena.zig` | 4 / 166 / 10 | Bump allocator for scratch memory: `alloc`, `free`, `remap`, `resize` (the last allocation only). | none (Sail's `scratch_*` in `Evm/Kernel/Scratch.lean` is a different arena, not an allocator spec) | machine-only (3 already closed) | Allocator. Meaning is ownership and disjointness, already stated in machine terms. |
| 8 | `stateless/executor/tx_signing.zig` | 3 / 1,207 / 90 | Re-encodes the access list, blob versioned hashes and EIP-7702 authorization list as RLP for the signing preimage. | `tx_signing_hash`, `auth_signing_hash` (`Evm/Lib/Rlp/Codecs/TransactionSigning.lean`) | model (M10) | Sail hashes the original witness byte span. Zesu re-encodes decoded fields. They agree by "re-encoding a canonically decoded item gives its bytes back", a lemma over M10 and the existing decoder compliance. |
| 9 | `stateless/rlp_decode.zig` | 4 / 3,568 / 210 | Decodes typed transaction fields (`decodeTxFields`, `txAccessList`), the parent header subset (`decodeParentHeader`), and a canonical u64 (`nextUint64`). | `decode_legacy_tx`, `decode_access_list_tx`, `decode_fee_market_tx`, `decode_blob_tx`, `decode_set_code_tx`, `decode_access_list` (`Evm/Lib/Rlp/Codecs/Transactions.lean`); `decode_parent_header_fields` (`Evm/Lib/Ssz/StatelessInput.lean`); `rlp_decode_uint64` (`Evm/Lib/Rlp/Decoding.lean`) | spec-sail (all 4 closed with compliance) | Already proved (`Compliance/DTF*.lean`, `TX*.lean`, `ParentHeaderSail.lean`, `RlpUint.lean`). The DTF divergences on malformed input are recorded in GO.md. |
| 10 | `stateless/stateless/ssz_output.zig` | 3 / 264 / 16 | SSZ `hash_tree_root` helpers: `htProgressiveByteList` (bytes → chunks → progressive root, mix in length), `progressiveRootAt`, `sparseRoot` (zero-padded Merkle root). | `htr_bytes_root`, `htr_transactions`, `merkleize` (`Evm/Lib/Htr.lean`) cover stable merkleization only. Progressive: none. | model (M2; `Fn/SszRoot/Model.lean` covers `sparseRoot` and `progressiveRootAt`) | The Sail revision predates EIP-7916/7495 (finding 2). |
| 11 | `stateless/mpt/main.zig` | 17 / 10,181 / 638 | Witness MPT. `verifyProofIndexed` walks from the root to a key through the node index and returns the value or absence. `verifyAccountIndexed` does the same for an account, then decodes it. `batchUpdateIndexed`, `batchUpdateNodeIndexed`, `updNodeEx*`, `upd*` apply sorted changes and return the new root (`updMakeLeaf`/`Extension`, `updEncodeBranch`, `collapseIndexed`, `updHashOrEmbed*`, `updRefEnc`, `updRlpBytes`, `updResolveRefExIndexed`). | Lookup: `trie_lookup`, `trie_walk`, `resolve_witness_ref`, `stateless_account_by_key`, `decode_state_account` (`Evm/Kernel/Storage.lean`). Update: `compute_state_root` (`Evm/Lib/StateTrie.lean`), `trie_root` (`Evm/Lib/Mpt/Trie.lean`), `account_trie_update`, `trie_branch`, `trie_leaf`, `trie_children_finish`, `trie_child_ref` (`Evm/Lib/Mpt/Updates.lean`), `child_ref`, `merge_ext_ref`, `rlp_write_hex_prefix` (`Evm/Lib/Mpt/Codec.lean`) | `verifyProofIndexed`, `verifyAccountIndexed`: spec-sail (against `trie_lookup` / `stateless_account_by_key`). Update functions: model (M9). Node encoders (`updMakeLeaf`, `updMakeExtension`, `updEncodeBranch`, `updRlpBytes`, `updRefEnc`, `updHashOrEmbed*`): model (M9 node encoding over M10). | The lookup walks are comparable step by step. The update algorithms are not (finding 6), so they meet at "root of the updated map". |
| 12 | `stateless/mpt/builder.zig` | 5 / 960 / 73 | `trieRoot`/`buildNode`: MPT root of sorted key/value pairs built from scratch (tx, withdrawal and receipt tries, and storage roots). `encodeRlpBytes`/`List`: RLP. `keccak256`: wrapper over `zkvm_keccak256`. | `indexed_trie_root`, `indexed_receipt_trie_root` (`Evm/Executor/Receipts.lean`), `transaction_trie_root`, `withdrawals_trie_root` (`Evm/Executor/Payload.lean`), `trie_root` (`Evm/Lib/Mpt/Trie.lean`); keccak: `keccakOfBytes` (`Evm/HostAxioms.lean:1262`, opaque) | `trieRoot`, `buildNode`: model (M9). `encodeRlp*`: model (M10). `keccak256`: model (M4). | Sail's indexed and pull roots are different algorithms. Keccak is opaque in Sail (finding 4). |
| 13 | `stateless/mpt/nibbles.zig` | 1 / 44 / 2 | `hpDecode`: hex-prefix (compact) path → nibbles and leaf flag. | `hex_prefix_decode_ref` (`Evm/Kernel/Storage.lean`); `scratch_hex_prefix_decode_ref` (`Evm/Lib/Mpt/Primitives.lean`) | spec-sail | Direct counterpart. |
| 14 | `stateless/mpt/node.zig` | 1 / 190 / 10 | `decodeNode`: RLP node → leaf, extension or branch (2 or 17 items). | `decode_input_trie_node`, `decode_input_branch_node`, `input_field_to_ref` (`Evm/Kernel/Storage.lean`) | spec-sail | Direct counterpart. |
| 15 | `stateless/mpt/rlp.zig` | 1 / 116 / 4 | `decodeItem`: one RLP item header (list/string, offset, length). | `rlp_decode_item`, `rlp_ref_hdr` (`Evm/Lib/Rlp/Decoding.lean`) | spec-sail (closed with compliance) | Already proved (`Compliance/RlpItem.lean`). |
| 16 | `stateless/db/main.zig` | 4 / 816 / 42 | `WitnessDatabase.basic`: account at an address from the witness (MPT proof under the parent state root), cached. `storage`: slot value, from the storage trie under the account's root. `codeByHash`: code from the witness codes, analysed. `deinit`: frees. | `stateless_account_by_key`, `k_aload`, `stateless_storage_by_key`, `k_sload` (`Evm/Kernel/Storage.lean`); `code_db_resolve`, `analyze_code` (`Evm/Host/Code.lean`) | `basic`, `storage`, `codeByHash`: spec-sail (through M7 for the cache). `deinit`: machine-only. | Direct counterparts. `deinit` is deallocation only. |
| 17 | `evm/context/journal.zig` | 15 / 6,564 / 321 | revm-style journaled state: `loadAccountMutOptionalCode` (load and warm an account, optionally its code), `sload`, `transfer`, `touchAccount`, `setCodeWithHash`, `addLog`, `addEip7708TransferLog`, `checkpointRevert`, `JournalEntry.revert` (undo one entry), `commitTx`, `discardTx`, `WarmAddresses.isCold`, `clearCoinbaseAndAccessList`, `AccessLog.deinit`, `Journal.deinit`. | `k_aload`, `k_sload`, `k_account_is_warm`, `k_account_mark_warm`, `k_slot_is_warm` (`Evm/Kernel/Storage.lean`); `k_transfer`, `store_account_info` (`Evm/Kernel/Accounts.lean`); `k_deploy_code` (`Evm/Kernel/Code.lean`); `k_log`, `k_emit_transfer_log` (`Evm/Kernel/Logs.lean`); `k_journal_checkpoint`, `k_journal_revert`, `k_journal_commit`, `k_tx_reset`, `k_tx_merge` (`Evm/Kernel/Lifecycle.lean`); reference semantics `applyInverse`, `referenceJournalRevert`, `referenceCommitTransaction`, `referenceBeginTransaction` (`Evm/HostAxioms.lean`, `Evm.Contracts`) | 13: spec-sail through M7. The 2 `deinit`: machine-only. | Each journal operation has a kernel counterpart over `HostState`. The abstraction from revm's `EvmState` plus entry list to `HostState` is M7. |
| 18 | `evm/interpreter/host.zig` | 20 / 4,134 / 198 | `JournalVTable.forDb` implementations called by the interpreter: `sload`, `sstore`, `tload`, `tstore`, `isStorageCold`, `isAddressCold`, `isAddressLoaded`, `accountInfo`, `loadAccountWithCode`, `emitLog`, `selfdestruct`, `blockHashDb`, `setupCall`/`finalizeCall`, `setupCreate`/`finalizeCreate`/`recordCreateTarget`; `createAddress`, `create2Address`; `Host.releaseOutput`. | `k_sload`, `k_sstore`, `k_tload`, `k_tstore`, `k_slot_is_warm`, `k_account_is_warm` (`Evm/Kernel/Storage.lean`); `k_log` (`Evm/Kernel/Logs.lean`); `k_selfdestruct`, `k_mark_created` (`Evm/Kernel/Selfdestruct.lean`); `k_blockhash`, `k_create_addr`, `k_create2_addr` (`Evm/Kernel/Environment.lean`); `run_call`, `run_create`, `executable_code` (`Evm/Evm/Execute.lean`); `create_address` (`Evm/Lib/Rlp/Codecs/Address.lean`), `create2_address` (`Evm/Lib/Address.lean`) | 19: spec-sail through M7. `releaseOutput`: machine-only. | Direct kernel counterparts. `releaseOutput` only frees memory. |
| 19 | `evm/interpreter/interpreter.zig` | 2 / 7,894 / 180 | `runDispatch`: the opcode loop (fetch, decode, gas, stack, memory; opcodes inlined from `opcodes/*.zig`, `stack.zig`, `gas.zig`), up to a halt or a call/create suspension. `Interpreter.deinit`: frees bytecode. | `interpret`, `fetch`, `decode_simple`, `read_push` (`Evm/Evm/Interpreter.lean`); `execute`, `execute_opcode` (`Evm/Evm/Execute.lean:2993`) and the `execute_*` per opcode; stack and memory in `Evm/Evm/Machine.lean`; costs in `Evm/Evm/Gas.lean` | `runDispatch`: spec-sail through M7 (the interpreter part). `deinit`: machine-only. | The opcode semantics match one for one. The frame representations differ: Zesu's struct versus Sail's registers and host stack/memory frames. |
| 20 | `evm/interpreter/instruction_context.zig` | 1 / 110 / 11 | `expandMemory`: charges memory-expansion gas and grows memory, or reports OOG. | `memory_expansion_cost`, `memory_access`, `expand_memory`, `charge_memory_word_gas` (`Evm/Evm/Gas.lean`) | spec-sail | Direct counterpart. |
| 21 | `evm/interpreter/opcodes/call.zig` | 1 / 115 / 6 | `resumeCall`: applies a child call result to the parent (push success, copy return data, refund gas). | `resume_call`, `resume_frame` (`Evm/Evm/Interpreter.lean`); `returndata_copy_prefix` (`Evm/Evm/Machine.lean`); `refund_gas`, `return_child_state_gas` (`Evm/Evm/Gas.lean`) | spec-sail | Direct counterpart. |
| 22 | `evm/handler/mainnet_builder.zig` | 2 / 9,889 / 341 | `ExecuteEvm.execute`: one transaction, validate → pre-execution (upfront charge, warming, authorizations) → frames → post-execution (refund, fees, coinbase). `executeIterative`: the frame stack without native recursion. | `process_transaction`, `check_transaction_validity`, `apply_transaction_upfront_effects`, `prewarm`, `process_auth_list`, `run_transaction_frame`, `settle_transaction` (`Evm/Evm/Transaction.lean`); `interpret`, `resume_frame` (`Evm/Evm/Interpreter.lean`); `suspend_frame`, `restore_frame` (`Evm/Evm/Machine.lean`) | spec-sail through M7 | Both drive a frame stack without recursion. Direct counterpart. |
| 23 | `evm/handler/validation.zig` | 1 / 382 / 35 | `validateInitialTxGas`: intrinsic gas and EIP-7623 floor; rejects when below them or when initcode is over the EIP-3860 limit. | `intrinsic_gas`, `legacy_intrinsic_gas`, `legacy_calldata_floor`, `transaction_initial_gas` (`Evm/Evm/Transaction.lean`); `initcode_size_allowed` (`Evm/Evm/Gas.lean`) | spec-sail | Direct counterpart. |
| 24 | `evm/handler/main.zig` | 1 / 352 / 11 | `ExecutionResult.deinit`: frees output and logs. | none | machine-only | Deallocation. |
| 25 | `evm/context/tx.zig` | 1 / 189 / 8 | `AccessList.deinit` | none | machine-only | Deallocation. |
| 26 | `evm/bytecode/main.zig` | 1 / 103 / 3 | `Bytecode.deinit`: frees the jump table. | none | machine-only | Deallocation. |
| 27 | `evm/precompile/main.zig` | 1 / 444 / 16 | `Precompiles.add`: inserts one precompile into the address → implementation table. | `precompile_id_for_address`, `precompile_active_at_fork` (`Evm/Kernel/Storage.lean`); `run_precompile_slice` (`Evm/Evm/Precompiles.lean`) | model (M8, map contents). The table as built is spec-sail against `precompile_id_for_address`. | `add` is a hash-map insert. Its meaning is the table it builds. |
| 28 | `zkvm/alt_fl_alloc.zig` | 4 / 529 / 20 | Free-list heap allocator: `alloc`, `free`, `remap`, `resize`. | none | machine-only (3 already closed) | Allocator. |
| 29 | `std/hash_map.zig` | 42 / 9,217 / 376 | `HashMapUnmanaged` per key/value type: `getIndex`, `getOrPutContext`, `put`, `putContext`, `grow`, `deinit`, and `AutoContext` equality. | none (Sail's maps are `assocGet`/`assocPut` association lists inside `HostState`) | model (M8). `getAutoEqlFn.eql` (2) and `deinit` (2): machine-only. | Callers' postconditions need the map's contents. Equality and freeing are byte-level facts. |
| 30 | `std/array_list.zig` | 12 / 1,479 / 112 | `append`, `appendSlice`, `ensureTotalCapacity`, `toOwnedSlice` per element type. | none | machine-only (3 already closed) | Content is a byte range plus a length, stated directly. No model needed. |
| 31 | `std/mem.zig` | 8 / 809 / 33 | `swap`, `rotate`, `eql`. | none | machine-only (4 already closed) | Generic copies and comparisons. Already `machine-only`. |
| 32 | `std/sort/block.zig` | 12 / 87,341 / 4,660 | `std.sort.block` (WikiSort) and `mergeInPlace` per element type and order: stable sort. | none in Sail. Sail's ordering is the host's: `acct_block_iter_begin` sorts by `accountSecureSortKey` (`Evm/HostAxioms.lean`). | model (M13, exists: `Fn/MergeInPlace/Model.lean`, used by `block__anon_10553`) | Meaning is "sorted permutation under the copy's order". Already used this way. |
| 33 | `std/Io/Writer.zig` | 5 / 236 / 18 | Formatting for log messages (`printIntAny`, `fixedDrain`, stubs). | none | machine-only | Formatting into a log buffer, which never reaches the public output. |
| 34 | `std/log.zig` | 2 / 180 / 16 | `log.err`: format, then `zkvm_log`. | none | machine-only | Logging has no observable effect on the output. |
| 35 | `std/builtin.zig` | 1 / 6 / 1 | Default panic → `root.panic`. | none | machine-only | Panic. |
| 36 | (no Zig source) | 29 / 5,422 / 171 | ZisK runtime and libc. `read_input`/`write_output`: platform I/O. `zkvm_keccak256` → `ziskos keccak256` (CSR `0x800` keccak-f). `zkvm_sha256` (CSR `0x805`). `zkvm_secp256k1_ecrecover` → `glv_*`, `inv_fn`, `sqrt_fp`, `lift_x` (CSRs `0x802`-`0x804`, `0x814`/`0x815`, `0x8f0`/`0x8f2`/`0x8c0`, `0xffe`). `memcpy`/`memmove`/`memset` (CSRs `0x813`/`0x816`). `__udivti3`/`u128_div_rem`. Rust `core::panicking`/slice-index panics. `zkvm_log`, `zkvm_abort` (ecall). `_start`, `_zisk_main`, `__cxa_finalize`. | keccak: `keccakOfBytes`. sha256: `sha256OfBytes`. ecrecover: `host_ecrecover`, `ecrecover_addr` (`Evm/HostAxioms.lean`, `Evm/Primitives/Crypto.lean`). All are opaque natives (finding 4). Input and output: `stateless_input`, `public_output_write` (`Evm/HostAxioms.lean:1292,1798`). Everything else: none. | keccak: model (M4). sha256: model (M6, exists). ecrecover and its 6 secp256k1 helpers: model (M5). `read_input`/`write_output`: model (M14, platform I/O). `memcpy`/`memmove`/`memset`: service (registered) / machine-only (closed). `__udivti3`, `u128_div_rem`: machine-only. Panics, `zkvm_log`, `zkvm_abort`, `_start`, `_zisk_main`, `__cxa_finalize`: machine-only. | Sail cannot specify crypto (opaque). I/O defines the regions the top relation reads and writes. Division is plain arithmetic. Panics and logging never reach the output, and the entry chain is plumbing. |

### Count by proposed level (222 functions)

[INFERENCE] These are counts per function from the table, not computed by `zmap`.

| Level | Functions |
|---|---|
| spec-sail | 4 `rlp_decode` + `decodeItem` (closed), `hpDecode`, `decodeNode`, `verifyProofIndexed`, `verifyAccountIndexed`, 3 `WitnessDatabase`, 13 journal, 19 host, `runDispatch`, `expandMemory`, `resumeCall`, 2 `mainnet_builder`, `validateInitialTxGas`, 2 system calls, `executeBlockStateless`, `transitionWithContext`, `extractPostState`, `detectAndRecord`, `guestMain`, `main`: 58 |
| model | 15 MPT update and encode (`mpt/main.zig`), 5 builder, 2 output, 4 `rlp_encode`, 3 `tx_signing`, 3 `ssz_output`, `computeHash`, `lessThan`, `Precompiles.add`, 38 hash map, 12 sort, keccak (2), sha256, ecrecover plus helpers (7), I/O (2): 97 |
| machine-only | allocators (8), array lists (12), `mem` (8), `deinit`s (7), `releaseOutput`, 2 hash-map `eql`, 2 hash-map `deinit`, formatting/log/panic (9 Zig + 7 Rust), `zkvm_log`/`zkvm_abort`, entry chain (3), division (2), `buildAccessedEntries.lt`, `memmove`/`memset`: 66 |
| service | `memcpy` (1) |

## Appendix: files present only through inlining

These have no target function of their own. Their code is checked as part of the host
function's proof, and their meaning enters that host's contract.

| File | Inlined into | Computes | EVM-Sail |
|---|---|---|---|
| `stateless/stateless/ssz.zig` | `guestMain` | v0.8.4 SSZ decode of the input | `decode_stateless_input_ref`, `decode_stateless_input`, `decode_block_header_ssz`, `decode_withdrawal` (`Evm/Lib/Ssz/StatelessInput.lean`), for the old layout. Model M1. |
| `stateless/stateless/run.zig` | `guestMain` | read → decode → execute → serialize; failure outputs | `sail_main` (`Evm/Main.lean`). Failure clause is model M3. |
| `stateless/hardfork.zig` | `guestMain`, `executeBlockStateless` | Fork from schema byte, fork predicates | `schema_protocol_profile` (`Evm/Primitives/ChainConfig.lean`), `Evm/Primitives/Fork.lean` |
| `stateless/executor/tx_decode.zig` | `executeBlockStateless` | Envelope type byte → `decodeTxFields` | `rlp_decode_tx` (`Evm/Lib/Rlp/Codecs/Transactions.lean`), `decode_transaction` (`Evm/Lib/Ssz/StatelessInput.lean`) |
| `stateless/executor/block_validation.zig` | `executeBlockStateless` | Header rules (gas limit, base fee, excess blob gas), post-execution checks (gas used, roots, bloom, BAL) | `validate_execution_payload`, `expected_payload_excess_blob_gas` (`Evm/Executor/Payload.lean`), `next_excess_blob_gas`, `blob_base_fee` (`Evm/Evm/Gas.lean`), `validate_executed_block` |
| `stateless/executor/block_rlp_size.zig` | `executeBlockStateless` | EIP-7934 block RLP size | none. Model M12. |
| `stateless/executor/bal.zig` | `executeBlockStateless`, `computeHash`, a sort | BAL decode, canonical encode, hash | `validate_block_access_list` (different method). Model M11. |
| `stateless/executor/bloom.zig` | `transitionWithContext` | Log bloom (3 bits per keccak) | `bloom_add_log_at`, `logs_bloom_for_logs`, `logs_bloom_or` (`Evm/Kernel/Logs.lean`) |
| `evm/interpreter/opcodes/{arithmetic,bitwise,comparison,control,memory,stack}.zig`, `stack.zig`, `memory.zig`, `gas.zig`, `instruction_result.zig`, `protocol_schedule.zig` | `runDispatch`, `executeIterative`, `execute`, `expandMemory`, `resumeCall` | Opcode bodies, stack, memory, gas tables | `execute_*` (`Evm/Evm/Execute.lean`), `Evm/Evm/Machine.lean`, `Evm/Evm/Gas.lean`, `alu_*` (`Evm/Prelude.lean`) |
| `evm/state/main.zig`, `evm/context/{block,context}.zig`, `evm/primitives/main.zig` | journal, host, hash maps | Account/state types, block env, address/slot hashing contexts | `Evm/Primitives/Account.lean`, `Evm/Kernel/Environment.lean`. Hashing contexts: M8. |
| `crypto/accelerators.zig`, `crypto/extern_bridge.zig` | 12 callers of keccak/sha256/ecrecover | Wrappers to `zkvm_*` | As row 36. |
| `std/{math,math/sqrt,mem/Allocator,meta,sort,fmt,hash/auto_hash,hash/wyhash}.zig` | array lists, hash maps, sorts, log | Overflow-checked arithmetic, allocator vtable dispatch, hashing for map placement | none needed. Map placement is irrelevant to M8's contents. |

## Lean models that would have to be written and trusted

Sizes are estimates in lines of Lean, by analogy with `Fn/SszRoot/Model.lean` (78 lines) and
`Fn/MergeInPlace/Model.lean` (224). Each model is reviewed once. Theorems that relate a model
to EVM-Sail are proof work, not trust, and are not counted here.

| # | Model | Needed by | Est. size | Status |
|---|---|---|---|---|
| M1 | zkevm@v0.8.4 input envelope: bytes → the fields Sail's `StatelessInput`/`StatelessInputRef` carry (payload request, witness, inline `chain_id`, public keys, schema byte) | `guestMain` (`ssz.zig`) | 350 | new. Not needed if EVM-Sail is re-vendored to v0.8.4. |
| M2 | Progressive SSZ `hash_tree_root` (EIP-7916 lists, EIP-7495 containers) of `SszNewPayloadRequest` | `ssz_output.zig`, `guestMain` | 250 (78 exist) | extend `Fn/SszRoot/Model.lean` |
| M3 | Public output: 43-byte `root ‖ verdict ‖ chain_id ‖ schema_id`, and the two failure outputs (decode failure: 43 zero bytes; execution failure: verdict 0) as a function of the Sail outcome (`.ok` / `throw Exit`) | `guestMain` | 80 | new |
| M4 | Keccak-256 (keccak-f[1600] plus sponge) and the ZisK keccak-f CSR `0x800` service | `zkvm_keccak256`, ziskos `keccak256`, every root and hash | 200 + 120 service | new. Plus the oracle hypothesis on `nativeAccelerateBytes 0` (finding 4). |
| M5 | secp256k1 ECDSA public-key recovery and address derivation (field and curve arithmetic, GLV, EIP-2 bound), plus the ZisK arith/curve CSR services (`0x802`-`0x804`, `0x814`/`0x815`, hint CSRs `0x8f0`/`0x8f2`/`0x8c0`, `0xffe`) | `zkvm_secp256k1_ecrecover` and 6 helpers; tx sender recovery and EIP-7702 | 500 + 250 services | new. Oracle hypothesis on selector 18. |
| M6 | SHA-256 | `zkvm_sha256`, SSZ roots, requests hash | 116 | exists (`Service/Sha256f.lean`). Review only. Oracle hypothesis on selector 1. |
| M7 | Abstraction from Zesu's heap state to EVM-Sail's `HostState` plus registers: revm `EvmState` with its `JournalEntry` list, warm addresses and slots, transient storage, logs, the `WitnessDatabase` cache, code DB, node index, BAL tracker; and the interpreter frame (pc, gas, stack, memory, return data) → Sail's `pc`, `gas_remaining`, `stack_top`, `evm_memory`, `returndata`, `frame_status`, `message` and host stack/memory frames | journal, host, interpreter, `mainnet_builder`, db, transition, system calls (about 50 functions) | 1,000-1,500 | new. The largest trusted object. Its adequacy should be argued against `Evm.Contracts.referenceWorldStateContract` (`Evm/HostAxioms.lean:736`). |
| M8 | Finite-map model of `std.HashMapUnmanaged`: metadata/tombstone layout → `K → Option V`, with `grow` preserving contents; one generic definition with per-copy layout configuration (rule 16) | 38 hash-map functions, `Precompiles.add`, M7 | 250 | new |
| M9 | Merkle-Patricia trie: the root of a finite map (YP Appendix D: hex-prefix, node RLP, inline-or-hash child reference), and witness authentication (a node set plus a root determines lookups) | `mpt/main.zig` updates, `builder.zig`, `computeStorageRootScratch`, the roots in `executeBlockStateless` | 350 | new |
| M10 | Pure RLP encoder (byte string, list, minimal unsigned integer), with "decode ∘ encode = id" for canonical items | `rlp_encode.zig`, `builder`/`mpt` encoders, `tx_signing.zig`, `encodeAccountRlp` | 100 | new |
| M11 | EIP-7928 canonical block access list from recorded events, with its RLP encoding and hash; equivalence with acceptance by Sail's `validate_block_access_list` | `computeHash`, `bal.zig`, BAL check in `executeBlockStateless` | 250 | new |
| M12 | EIP-7934 block RLP size from payload fields | `block_rlp_size.zig` (inside `executeBlockStateless`) | 120 | new. No Sail counterpart at all. |
| M13 | Sorted permutation under a per-copy order | 12 `sort.block` functions and their order functions | 224 | exists (`Fn/MergeInPlace/Model.lean`, `Fn/BaLessThan`). Review only. |
| M14 | ZisK I/O: the input region `read_input` exposes (CSR `0x8f0`/`0x8c0` hint path), and the output `write_output` produces (public output via `0x813`, `marchid`) | `guestMain`'s `Pre`/`Post` (step 2) | 100 | new (a service, emulator-tested like `Service/*.lean`) |

Total new trusted text: about 3,600-4,100 lines, of which M7 is 1,000-1,500. Existing models to
review: M6 and M13 (about 340 lines) and `Fn/SszRoot/Model.lean` (78). If EVM-Sail is
re-vendored to zkevm@v0.8.4, M1 and most of M2/M3 go away (about 600 lines), but every closed
compliance proof would have to be re-checked against the new revision.

Not in the target set yet. When the roughly 10 unresolved indirect calls resolve, the
precompile implementations (modexp, bn254, BLS12-381, KZG, blake2f, ripemd160, p256) will
enter. EVM-Sail treats them as opaque natives too (`accelerator_*`, `Evm/HostAxioms.lean`).
Each would add one more oracle hypothesis and a model or service of its own.

## S35 contingency

EVM-Sail **has** block-level definitions: `execute_block_body` (`Evm/Executor/Block.lean`),
`verify_stateless_payload` (`Evm/Executor/Stateless.lean`) and `sail_main` (`Evm/Main.lean`).
The contingency "no definition at the block level" does not apply. What does apply is narrower:
the vendored revision's **envelope** (input layout, output layout, request root) is for an
older zkevm schema than the pinned Zesu (finding 2). Its Lean model also writes no output on
failure (finding 3), and its crypto is opaque (finding 4). Step 3 can state `ZesuCorrect` with
the execution part over Sail's block-level definitions and the envelope over M1-M3 and M14.
Those models are fields of step 2's parameter record, together with the oracle hypotheses for
keccak, sha256 and ecrecover.

## Recommended level for every file

The level steps 2 to 4 proceed on (S35, `DECISIONS.md` D-S35.1 to D-S35.12). "spec-sail" means
the file's functions are related to EVM-Sail definitions (through M7 where the state is Zesu's
heap); "model" a Lean model we write; "machine-only" no model, for the reason in the table above.
Where a file mixes levels, the first named is the file's recommended level and the exceptions
follow.

Added by step 2: M15, the resource model (`Params.fits`: the run fits ZisK's heap and stack),
because `guestMain` aborts or returns an error when an allocation fails. Written in step 2: M3
(`resultBytes`, `failedOutput`) and M14 (`InputAt`, `IoFresh`, `Published`). Fields of
`GuestMain.Params`, not written: M1, M2, M12, M15, and the accelerators (`accel`) with the oracle
hypothesis.

| # | File | Recommended level |
|---|---|---|
| 1 | `zkvm/root.zig` | spec-sail: `guestMain`, `main` (execution over `verify_stateless_payload`; envelope models M1, M2, M3, M14, M12, M15 and the oracle hypothesis: `Fn/GuestMain/Model.lean`); `panic` machine-only |
| 2 | `stateless/executor/main.zig` | spec-sail (M9, M11, M12 inside); `lt` machine-only |
| 3 | `stateless/executor/transition.zig` | spec-sail through M7; `computeHash` model (M11); `lessThan` model (exists) |
| 4 | `stateless/executor/system_calls.zig` | spec-sail through M7 |
| 5 | `stateless/executor/output.zig` | model (M9, M10) |
| 6 | `stateless/executor/rlp_encode.zig` | model (M10) |
| 7 | `stateless/executor/scratch_arena.zig` | machine-only |
| 8 | `stateless/executor/tx_signing.zig` | model (M10) |
| 9 | `stateless/rlp_decode.zig` | spec-sail |
| 10 | `stateless/stateless/ssz_output.zig` | model (M2) |
| 11 | `stateless/mpt/main.zig` | model (M9) for the updates and encoders; `verifyProofIndexed`, `verifyAccountIndexed` spec-sail |
| 12 | `stateless/mpt/builder.zig` | model (M9, M10, M4) |
| 13 | `stateless/mpt/nibbles.zig` | spec-sail |
| 14 | `stateless/mpt/node.zig` | spec-sail |
| 15 | `stateless/mpt/rlp.zig` | spec-sail |
| 16 | `stateless/db/main.zig` | spec-sail (M7 for the cache); `deinit` machine-only |
| 17 | `evm/context/journal.zig` | spec-sail through M7; 2 `deinit` machine-only |
| 18 | `evm/interpreter/host.zig` | spec-sail through M7; `releaseOutput` machine-only |
| 19 | `evm/interpreter/interpreter.zig` | spec-sail through M7; `deinit` machine-only |
| 20 | `evm/interpreter/instruction_context.zig` | spec-sail |
| 21 | `evm/interpreter/opcodes/call.zig` | spec-sail |
| 22 | `evm/handler/mainnet_builder.zig` | spec-sail through M7 |
| 23 | `evm/handler/validation.zig` | spec-sail |
| 24 | `evm/handler/main.zig` | machine-only |
| 25 | `evm/context/tx.zig` | machine-only |
| 26 | `evm/bytecode/main.zig` | machine-only |
| 27 | `evm/precompile/main.zig` | model (M8) |
| 28 | `zkvm/alt_fl_alloc.zig` | machine-only |
| 29 | `std/hash_map.zig` | model (M8); `eql`, `deinit` machine-only |
| 30 | `std/array_list.zig` | machine-only |
| 31 | `std/mem.zig` | machine-only |
| 32 | `std/sort/block.zig` | model (M13, exists) |
| 33 | `std/Io/Writer.zig` | machine-only |
| 34 | `std/log.zig` | machine-only |
| 35 | `std/builtin.zig` | machine-only |
| 36 | (no Zig source) | model: keccak (M4), sha256 (M6), ecrecover (M5), `read_input`/`write_output` (M14, written: `Fn/GuestMain/Spec.lean`); service: `memcpy`; machine-only: `memmove`, `memset`, division, panics, `zkvm_log`, `zkvm_abort`, entry chain |
