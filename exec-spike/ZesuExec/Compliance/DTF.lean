import ZesuExec.Compliance.DTFAgree
import ZesuExec.Compliance.DTFEval
import ZesuExec.Fn.DTF.Proof
import ZesuExec.Sail.Run

/-!
# DTF `rlp_decode.decodeTxFields`: compliance with EVM-Sail's `decode_*_tx`

No zesislar transcription exists for this function; the meaning and its divergence classes are
stated here, in the style of `Compliance/TX.lean`.

(a) The candidate is `Fn.DTF.decode t payload` (the reference decoder `Fn.DTF.body`); `DTF.Post`
states the outcome through it.

(b) `sailRun t limit raw pk sender payload σ` is EVM-Sail's decoder for envelope type `t ≤ 4`
(`decode_legacy_tx`, `decode_access_list_tx`, `decode_fee_market_tx`, `decode_blob_tx` with blob
limit `limit`, `decode_set_code_tx`) on a cursor over the stateless input holding `payload`, from
register state `σ`. `dtf_candidate_agrees`: on `decodeTxFields`'s domain (`Fn.DTF.Domain`, and at
most `2^30` payload bytes), for every blob limit, signing inputs and register state, Sail's result
relates to the candidate (`TxRelates`: a returned record shows the fields `Agree` compares with
the candidate's transaction; the `fatal_error` exit is the candidate's rejection; Sail's own
signing-hash failures relate to anything), or a listed divergence class applies (`dtfBugs`,
triggers `bugTrigger`). Each class has a witness below, checked by `decide`, on which the
binary's decoder and Sail's differ.

(c) `dtf_compliance_of` / `dtf_compliance_sail_of`: from a `Spec` of DTF, the binary reaches a
state satisfying `Post` whose input satisfies the meaning; the `_sail` form transfers it to the
Sail RISC-V model by `sail_reaches`. `dtf_compliance` / `dtf_compliance_sail` specialise them to
`dtf_spec`.
-/

namespace ZesuExec.Compliance.DTF
open ZesuExec ZesuExec.Fn.F2 ZesuExec.Compliance

/-! ## (b) Sail's decoders against the candidate -/

/-- EVM-Sail's decoder for envelope type `t ≤ 4` on the stateless input holding `payload`. -/
def sailRun (t limit : Nat) (raw pk : Evm.Defs.StatelessInputSlice)
    (sender : Vector (BitVec 8) 20) (payload : List Byte) (σ : SailRegs) : Σ k, TxResult k :=
  match t with
  | 0 => ⟨_, ((Evm.Functions.decode_legacy_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ⟩
  | 1 => ⟨_, ((Evm.Functions.decode_access_list_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ⟩
  | 2 => ⟨_, ((Evm.Functions.decode_fee_market_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ⟩
  | 3 => ⟨_, ((Evm.Functions.decode_blob_tx raw pk limit sender (whole payload)).run
      (hostOf payload)).run σ⟩
  | _ => ⟨_, ((Evm.Functions.decode_set_code_tx raw pk sender (whole payload)).run
      (hostOf payload)).run σ⟩

theorem sail_eval (t limit : Nat) (ht : t ≤ 4) (payload : List Byte)
    (hlen : payload.length ≤ 2 ^ 30) (raw pk : Evm.Defs.StatelessInputSlice)
    (sender : Vector (BitVec 8) 20) (σ : SailRegs) :
    SailRelates payload (sailRun t limit raw pk sender payload σ).2 (sailDecode t limit payload) := by
  obtain rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · exact legacy_eval payload hlen limit raw pk sender σ
  · exact access_list_tx_eval payload hlen limit raw pk sender σ
  · exact fee_market_eval payload hlen limit raw pk sender σ
  · exact blob_eval payload hlen limit raw pk sender σ
  · exact set_code_eval payload hlen limit raw pk sender σ

/-- A Sail run relates to the candidate: a returned record shows the view of some `v` that agrees
with the candidate's transaction, the `fatal_error` exit is the candidate's rejection, any other
failure (Sail's signing-hash encoder) relates to anything. -/
def TxRelates (payload : List Byte) {k : Nat} : TxResult k → Option Fn.DTF.Tx → Prop
  | .ok (f, _) _, o => ∃ tx v, o = some tx ∧ Agree tx v ∧ SailShows payload f v
  | .error .Exit _, o => o = none
  | .error _ _, _ => True

theorem txRelates_of {payload : List Byte} {k : Nat} {r : TxResult k} {o : Option Fn.DTF.Tx}
    {s : Option SView} (h1 : SailRelates payload r s) (h2 : CandRel o s) : TxRelates payload r o := by
  rcases r with ⟨⟨f, hs⟩, σ'⟩ | ⟨e, σ'⟩
  · obtain ⟨v, rfl, hv⟩ := h1
    rcases h2 with ⟨-, h⟩ | ⟨tx, v', ho, hv', ha⟩
    · cases h
    · cases hv'
      exact ⟨tx, v, ho, ha, hv⟩
  · cases e <;> simp_all [SailRelates, TxRelates, CandRel]

/-- The meaning of `decodeTxFields` modulo its divergence classes: for every blob limit, signing
inputs and Sail register state, Sail's decoder for type `t` relates to the candidate, or a listed
class applies. -/
def DtfMeaningModuloKnownBugs (t : Nat) (payload : List Byte) : Prop :=
  ∀ limit raw pk sender σ,
    TxRelates payload (sailRun t limit raw pk sender payload σ).2 (Fn.DTF.decode t payload) ∨
      ∃ bug ∈ dtfBugs, bugTrigger t limit payload bug = true

/-- `dtf_candidate_agrees`: on the domain the meaning holds. -/
theorem dtf_candidate_agrees (t : Nat) (ht : t ≤ 4) (payload : List Byte)
    (hd : Fn.DTF.Domain t payload) (hl : payload.length ≤ 2 ^ 30) :
    DtfMeaningModuloKnownBugs t payload := fun limit raw pk sender σ => by
  rcases decode_rel t limit ht payload hd hl with h | h
  · exact .inl (txRelates_of (sail_eval t limit ht payload hl raw pk sender σ) h)
  · exact .inr h

/-! ## (c) Compliance of the binary -/

/-- The final-state property of `dtf_compliance_of`: `Post`, and the input meets the meaning. -/
def Compliant (A : Fn.AllocContract zesuImage) (g : Fn.DTF.Params) (m m' : Machine) : Prop :=
  Fn.DTF.Post A g m m' ∧ DtfMeaningModuloKnownBugs (m.reg 12).toNat g.payload

theorem pre_facts {A : Fn.AllocContract zesuImage} {g : Fn.DTF.Params} {m : Machine}
    (h : Fn.DTF.Pre A g m) :
    (m.reg 12).toNat ≤ 4 ∧ Fn.DTF.Domain (m.reg 12).toNat g.payload ∧
      g.payload.length ≤ 2 ^ 30 := by
  have hl := Fn.DTF.len_le h
  obtain ⟨-, -, -, -, -, -, -, -, -, ht, -, -, hlen, hd, -⟩ := h
  exact ⟨ht, hd, by omega⟩

/-- Compliance from a `Spec` of DTF (`dtf_compliance` takes `dtf_spec`). -/
theorem dtf_compliance_of {bound : Nat} {A : Fn.AllocContract zesuImage} {g : Fn.DTF.Params}
    (hspec : Spec zesuImage Fn.DTF.entry bound (Fn.DTF.Pre A g) (Fn.DTF.Post A g))
    (m : Machine) (hpc : m.pc.toNat = Fn.DTF.entry) (hpre : Fn.DTF.Pre A g m) :
    Reaches zesuImage bound (Compliant A g m) m :=
  have hf := pre_facts hpre
  (hspec m hpc hpre).mono (Nat.le_refl _) fun _ hp =>
    ⟨hp, dtf_candidate_agrees _ hf.1 g.payload hf.2.1 hf.2.2⟩

/-- `dtf_compliance_of` on the Sail RISC-V model, by `sail_reaches`. -/
theorem dtf_compliance_sail_of {bound : Nat} {A : Fn.AllocContract zesuImage}
    {g : Fn.DTF.Params}
    (hspec : Spec zesuImage Fn.DTF.entry bound (Fn.DTF.Pre A g) (Fn.DTF.Post A g))
    {m : Machine} {s : BinaryFv.RiscV.State} (h : SailLink.Rel zesuImage m s)
    (hpc : m.pc.toNat = Fn.DTF.entry) (hpre : Fn.DTF.Pre A g m) :
    SailLink.SailReaches zesuImage bound
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ Compliant A g m m') s :=
  SailLink.sail_reaches h (dtf_compliance_of hspec m hpc hpre)

/-- DTF complies with EVM-Sail's transaction decoders modulo the listed divergence classes. -/
theorem dtf_compliance (g : Fn.DTF.Params) (m : Machine)
    (hpc : m.pc.toNat = Fn.DTF.entry) (hpre : Fn.DTF.Pre Fn.Alloc.contract g m) :
    Reaches zesuImage Fn.DTF.bound (Compliant Fn.Alloc.contract g m) m :=
  dtf_compliance_of (Fn.DTF.dtf_spec g) m hpc hpre

/-- `dtf_compliance` on the Sail RISC-V model, by `sail_reaches`. -/
theorem dtf_compliance_sail (g : Fn.DTF.Params) {m : Machine}
    {s : BinaryFv.RiscV.State} (h : SailLink.Rel zesuImage m s)
    (hpc : m.pc.toNat = Fn.DTF.entry) (hpre : Fn.DTF.Pre Fn.Alloc.contract g m) :
    SailLink.SailReaches zesuImage Fn.DTF.bound
      (fun s' => ∃ m', SailLink.Rel zesuImage m' s' ∧ Compliant Fn.Alloc.contract g m m') s :=
  dtf_compliance_sail_of (Fn.DTF.dtf_spec g) h hpc hpre

/-! ## Witnesses

One payload per class: the binary's decoder and Sail's closed form (`sailDecode`, which every Sail
run relates to by `sail_eval`) differ on it, and only that class's trigger holds. -/

/-- Exactly the class `bug` triggers on `payload`. -/
def only (t limit : Nat) (payload : List Byte) (bug : DtfBug) : Bool :=
  dtfBugs.filter (bugTrigger t limit payload) == [bug]

/-- Legacy, nine empty strings: both accept, no class triggers. -/
def agreeWitness : List Byte := List.replicate 9 0x80

example : (Fn.DTF.decode 0 agreeWitness).isSome ∧ (sailDecode 0 0 agreeWitness).isSome ∧
    dtfBugs.all (fun b => !bugTrigger 0 0 agreeWitness b) := by decide

/-- `uintNonCanonical`: the nonce `81 00`; the binary folds it to 0, Sail rejects. -/
def uintWitness : List Byte := [0x81, 0x00] ++ List.replicate 8 0x80

example : (Fn.DTF.decode 0 uintWitness).isSome ∧ sailDecode 0 0 uintWitness = none ∧
    only 0 0 uintWitness .uintNonCanonical := by decide

/-- `nonceOver8`: a 9-byte nonce; the binary clamps it to `2^64 - 1`, Sail decodes it. -/
def nonceWitness : List Byte := [0x89] ++ List.replicate 9 1 ++ List.replicate 8 0x80

example : (Fn.DTF.decode 0 nonceWitness).map (·.nonce) = some (2 ^ 64 - 1) ∧
    (sailDecode 0 0 nonceWitness).map (·.nonce) = some (bigEndian (List.replicate 9 1)) ∧
    only 0 0 nonceWitness .nonceOver8 := by decide

/-- `feeOver16`: a 17-byte gas price; the binary clamps it to `2^128 - 1`, Sail decodes it. -/
def feeWitness : List Byte := [0x80, 0x91] ++ List.replicate 17 1 ++ List.replicate 7 0x80

example : (Fn.DTF.decode 0 feeWitness).map (·.gasPrice) = some (2 ^ 128 - 1) ∧
    (sailDecode 0 0 feeWitness).map (·.maxFee) = some (bigEndian (List.replicate 17 1)) ∧
    only 0 0 feeWitness .feeOver16 := by decide

/-- `toLength`: a 19-byte recipient; the binary rejects, Sail accepts. -/
def toWitness : List Byte :=
  List.replicate 3 0x80 ++ [0x93] ++ List.replicate 19 1 ++ List.replicate 5 0x80

example : Fn.DTF.decode 0 toWitness = none ∧ (sailDecode 0 0 toWitness).isSome ∧
    only 0 0 toWitness .toLength := by decide

/-- `dataList`: the data field is the empty list; the binary rejects, Sail accepts. -/
def dataWitness : List Byte := List.replicate 5 0x80 ++ [0xc0] ++ List.replicate 3 0x80

example : Fn.DTF.decode 0 dataWitness = none ∧ (sailDecode 0 0 dataWitness).isSome ∧
    only 0 0 dataWitness .dataList := by decide

/-- `vOver8`: an EIP-2930 `v` of 9 bytes; the binary rejects, Sail accepts. -/
def vWitness : List Byte := List.replicate 7 0x80 ++ [0xc0, 0x89] ++ List.replicate 9 1 ++ [0x80, 0x80]

example : Fn.DTF.decode 1 vWitness = none ∧ (sailDecode 1 0 vWitness).isSome ∧
    only 1 0 vWitness .vOver8 := by decide

/-- `blobHashHeader`: a blob hash with the long header `b8 20`; the binary accepts, Sail rejects. -/
def blobHeaderWitness : List Byte :=
  List.replicate 8 0x80 ++ [0xc0, 0x80, 0xe2, 0xb8, 0x20] ++ List.replicate 32 1 ++
    List.replicate 3 0x80

example : (Fn.DTF.decode 3 blobHeaderWitness).isSome ∧ sailDecode 3 1 blobHeaderWitness = none ∧
    only 3 1 blobHeaderWitness .blobHashHeader := by decide

/-- `blobHashVersion`: a blob hash with version byte 2; the binary accepts, Sail rejects. -/
def blobVersionWitness : List Byte :=
  List.replicate 8 0x80 ++ [0xc0, 0x80, 0xe1, 0xa0, 0x02] ++ List.replicate 31 1 ++
    List.replicate 3 0x80

example : (Fn.DTF.decode 3 blobVersionWitness).isSome ∧ sailDecode 3 1 blobVersionWitness = none ∧
    only 3 1 blobVersionWitness .blobHashVersion := by decide

/-- `blobCountAboveLimit`: one valid blob hash under blob limit 0; the binary accepts, Sail
rejects. -/
def blobCountWitness : List Byte :=
  List.replicate 8 0x80 ++ [0xc0, 0x80, 0xe1, 0xa0, 0x01] ++ List.replicate 31 1 ++
    List.replicate 3 0x80

example : (Fn.DTF.decode 3 blobCountWitness).isSome ∧ sailDecode 3 0 blobCountWitness = none ∧
    (sailDecode 3 1 blobCountWitness).isSome ∧ only 3 0 blobCountWitness .blobCountAboveLimit := by
  decide

/-- `authTupleFields`: one empty authorization tuple; the binary rejects, Sail accepts. -/
def authWitness : List Byte := List.replicate 8 0x80 ++ [0xc0, 0xc1, 0xc0] ++ List.replicate 3 0x80

example : Fn.DTF.decode 4 authWitness = none ∧ (sailDecode 4 0 authWitness).isSome ∧
    only 4 0 authWitness .authTupleFields := by decide

/-- `trailingBytes`: a tenth item after a legacy transaction; the binary accepts, Sail rejects. -/
def trailingWitness : List Byte := List.replicate 10 0x80

example : (Fn.DTF.decode 0 trailingWitness).isSome ∧ sailDecode 0 0 trailingWitness = none ∧
    only 0 0 trailingWitness .trailingBytes := by decide

/-- TX's `accessListAddressLength` in an EIP-2930 envelope: the binary rejects, Sail accepts. -/
def alAddressWitness : List Byte :=
  List.replicate 7 0x80 ++ Compliance.TX.addressWitness ++ List.replicate 3 0x80

example : Fn.DTF.decode 1 alAddressWitness = none ∧ (sailDecode 1 0 alAddressWitness).isSome ∧
    only 1 0 alAddressWitness (.tx .accessListAddressLength) := by decide

/-- TX's `accessListKeyLength`: the binary rejects, Sail accepts. -/
def alKeyWitness : List Byte :=
  List.replicate 7 0x80 ++ Compliance.TX.keyWitness ++ List.replicate 3 0x80

example : Fn.DTF.decode 1 alKeyWitness = none ∧ (sailDecode 1 0 alKeyWitness).isSome ∧
    only 1 0 alKeyWitness (.tx .accessListKeyLength) := by decide

/-- TX's `accessListEntryTrailingBytes`: the binary accepts, Sail rejects. -/
def alTrailingWitness : List Byte :=
  List.replicate 7 0x80 ++ Compliance.TX.trailingWitness ++ List.replicate 3 0x80

example : (Fn.DTF.decode 1 alTrailingWitness).isSome ∧ sailDecode 1 0 alTrailingWitness = none ∧
    only 1 0 alTrailingWitness (.tx .accessListEntryTrailingBytes) := by decide

/--
info: 'ZesuExec.Compliance.DTF.dtf_candidate_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dtf_candidate_agrees

end ZesuExec.Compliance.DTF
