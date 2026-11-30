# Review pack: `decodeTxFields` divergence classes (Zesu vs EVM-Sail)

Function `rlp_decode.decodeTxFields` (`f_8000050c`). `map/reviews.json:50-56`: `contract: draft`,
`review: unreviewed`. Paths are relative to `exec-spike/` unless they start with `ZS/` (pinned
Zesu `b5483dda`, `/home/cody/zesislar/_build/p0c-zesu-source/src`) or `ES/`
(`vendor/evm-sail-lean/Evm/Lib/Rlp`).

## 1. The statement in plain language

For a transaction type `t ≤ 4` and a payload in the decoder's domain (at most 2^30 bytes), the
binary's result is the reference decoder's (`Fn.DTF.decode`, a Lean transcription of the Zig
source), and for every blob limit, signing input and Sail register state, EVM-Sail's decoder for
that type either agrees with the reference decoder on the compared fields, or one of 14 listed
divergence classes is triggered somewhere in the payload. A triggered class excuses the whole
payload, not just one field.

The 14 classes (`ZesuExec/Compliance/DTFAgree.lean:112-149`), with where each side does it:

| class | Zesu (accepts/rejects) | EVM-Sail |
|---|---|---|
| `uintNonCanonical` | folds a leading-zero integer: `ZS/stateless/rlp_decode.zig:435-469` (no canonical check) | rejects: `ES/Decoding.lean:616-620`, `:625-630` |
| `nonceOver8` | clamps to 2^64-1: `rlp_decode.zig:447-449` | u256: `ES/Codecs/Transactions.lean:500`; 7702 uint64: `:800` |
| `feeOver16` | clamps to 2^128-1: `rlp_decode.zig:455-457` | `rlp_decode_u256` (`Transactions.lean:492`), word ≤ 32 bytes: `ES/Decoding.lean:607-620` |
| `toLength` | rejects len ∉ {0,20}: `rlp_decode.zig:478-479` | `is_create := content_len == 0`, word: `Transactions.lean:503` |
| `dataList` | rejects a list: `rlp_decode.zig:424` | `tx_input_span` takes the content: `Transactions.lean:416-426` |
| `vOver8` | `txU64` rejects >8 bytes: `rlp_decode.zig:437` (typed `v`, e.g. `:361`) | `rlp_decode_word`, ≤ 32 bytes: `Transactions.lean:564`, `ES/Decoding.lean:607-611` |
| `blobHashHeader` | any 32-byte string: `rlp_decode.zig:555` | needs prefix `0xA0`: `Transactions.lean:216-217` |
| `blobHashVersion` | no version check: `rlp_decode.zig:549-560` | version `0x01`: `Transactions.lean:219-221` |
| `blobCountAboveLimit` | no limit: `rlp_decode.zig:549` | `count <b limit`: `Transactions.lean:223-225` |
| `authTupleFields` | checks each tuple field: `rlp_decode.zig:580-588` | only "is a list": `Transactions.lean:267-269` |
| `trailingBytes` | never reads past the last field: `rlp_decode.zig:415` | `rlp_cursor_expect_end`: `Transactions.lean:490` (`ES/Decoding.lean:208`) |
| `.tx accessList{Address,Key}Length`, `EntryTrailingBytes` | TX's classes inside the access list: `rlp_decode.zig:503-536` | `Transactions.lean:159-160` |

## 2. The Lean statement

- Meaning: `DtfMeaningModuloKnownBugs t payload` (`ZesuExec/Compliance/DTF.lean:84-87`) := for all
  `limit raw pk sender σ`, `TxRelates payload (sailRun …).2 (Fn.DTF.decode t payload)` or
  `∃ bug ∈ dtfBugs, bugTrigger t limit payload bug`.
- `TxRelates` (`DTF.lean:66-69`): Sail `.ok` ⇒ the candidate is `some tx` with `Agree tx v`; Sail's
  `Exit` (`fatal_error`) ⇒ candidate `none`; **any other Sail error relates to anything** (`:69`).
- Triggers: `bugTrigger` (`DTFAgree.lean:218-223`), per-field `fieldBug` (`:187-207`) over the
  field schedule `sched` (`:101-108`).
- Agreement on the domain: `dtf_candidate_agrees` (`DTF.lean:90-95`).
- End theorems: `Compliant A g m m' := DTF.Post A g m m' ∧ DtfMeaningModuloKnownBugs …`
  (`DTF.lean:100-101`); `dtf_compliance` (`:131-134`), `dtf_compliance_sail` (`:137-142`).
- Machine contract it rests on: `Fn.DTF.Pre` (`ZesuExec/Fn/DTF/Spec.lean:326-343`, `t ≤ 4` at
  `:334`, `Domain` at `:255-256`) and `Fn.DTF.Post` (`Spec.lean:348-359`).
- Witnesses, one per class, by `decide`: `DTF.lean:153-255` (`only` = exactly this class
  triggers, `:150-151`).

## 3. Source lines it rests on

- Zig: `ZS/stateless/rlp_decode.zig:308-416` (`decodeTxFields`), `:420-599` (field helpers).
  Note `STATEMENTS.md:562` cites `:420-588`; `txAuthList` runs to `:599`.
- Legacy `v`: `rlp_decode.zig:344-349` uses `@intCast((v_raw - 35) / 2)`; the statement follows
  the release binary, which truncates (`STATEMENTS.md:589-595`, snapshot `legacy_v_huge`,
  `tools/snap_inputs/decodeTxFields.json:25-32`).
- EVM-Sail: `ES/Codecs/Transactions.lean:461-519` (legacy), `:530-` (2930), `:679-` (4844),
  `:759-` (7702); the closed form `sailDecode` and `sail_eval` (`DTF.lean:52-61`).

## 4. A concrete input the statement gets wrong

**Accepts a binary that rejects valid transactions.** Payload `legacy_eip155`
(`tools/snap_inputs/decodeTxFields.json:7-13`, type 0, a well-formed EIP-155 transfer). `Post`'s
last conjunct is `(∃ tx, decode … = some tx ∧ code 0 ∧ TxAt …) ∨ code = 3`
(`Spec.lean:357-359`), and the meaning conjunct of `Compliant` is about `Fn.DTF.decode`, not about
the machine's result (`DTF.lean:100-101`). So a binary that returned `error.InvalidBlock` (code 3)
on this payload would satisfy `Compliant`. `STATEMENTS.md:583-586` records this as open point 1.

**Accepts any decode on any payload with a trigger.** `trailingWitness = 10 × 0x80`
(`DTF.lean:231-234`) triggers `trailingBytes`, so `DtfMeaningModuloKnownBugs 0 trailingWitness`
holds whatever `Fn.DTF.decode 0` returns; a reference decoder that read nonce `5` there would
still satisfy it. Machine-vs-reference correctness is carried only by `Post`.

## 5. Tests that exist and what they do not cover

- Witnesses (`DTF.lean:153-255`): each class has one payload on which `Fn.DTF.decode` and
  `sailDecode` differ and only that class triggers, plus `agreeWitness` (`:154-157`) where none
  triggers. These compare against `sailDecode` (the closed form), which is tied to the generated
  EVM-Sail functions by proof (`sail_eval`, `DTF.lean:52-61`), not by running them.
- Unicorn snapshots: 19 (`test/snapshots/DTF/`, inputs `tools/snap_inputs/decodeTxFields.json`),
  checked against `Post` by `post_snapshot` (`ZesuExec/Fn/DTF/Proof.lean:56`). Cases touching a
  class: `eip1559_nonce_9_bytes` (`json:79`, nonceOver8), `noncanonical_int` (`:88`,
  uintNonCanonical), `legacy_to_19_bytes` (`:106`, toLength), `eip2930_al_address_19` (`:133`,
  TX address length). These test the binary against `Post`, not against Sail.
- Not covered by any snapshot: `feeOver16`, `dataList`, `vOver8`, `blobHashHeader`,
  `blobHashVersion`, `blobCountAboveLimit`, `authTupleFields`, `trailingBytes`, TX key length and
  entry trailing bytes (no case id or note names them, `json:7-169`).
- Not tested at all: completeness of the class list. Nothing shows the 14 classes are the only
  differences; `dtf_candidate_agrees` proves it for the domain, so the list is complete *relative
  to* `sailDecode`, `Agree` (fields not compared: `STATEMENTS.md:649-650`) and `TxRelates` (`:69`).
- `Fits`/`Domain` (`Spec.lean:247-256`) is checked on the 19 snapshot inputs only by an uncommitted
  scratch file (`STATEMENTS.md:617-620`).

## 6. Questions the reviewer must answer

1. Is each class a real difference you accept for the block-level proof (consensus: Zesu accepts
   what EVM rejects for `uintNonCanonical`, `blobHashHeader`, `blobHashVersion`,
   `blobCountAboveLimit`, `trailingBytes`, `alTrailing`)? Which must become Zesu bugs to report?
2. Should a class excuse the whole payload (`∃ bug` at `DTF.lean:87`) or only its field, with the
   other fields still compared?
3. Should `Post` tie code 3 to `decode = none` and bound allocation failure, as TX's
   `OutcomeAllowed` does (`STATEMENTS.md:583-586`)? Without it, §4's first example passes.
4. Is `TxRelates`'s `True` for Sail's non-`Exit` errors (`DTF.lean:69`; the signing hash,
   `STATEMENTS.md:641-643`) acceptable?
5. Is following the release binary's truncation of `@intCast` for legacy `v ≥ 2^65 + 35`
   (`rlp_decode.zig:345`, illegal behaviour in a safe build) the right model?
6. `blobCountAboveLimit` quantifies over every limit (`DTF.lean:85`); should the limit be the
   fork's constant instead?
7. Are the fields not compared (hash values, tuple contents, access-list bytes,
   `STATEMENTS.md:649-650`) checked elsewhere, or does the final theorem need them?
