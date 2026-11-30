import ZesuExec.Sail.Forms.RegWrite
import ZesuExec.Sail.Forms.Load
import ZesuExec.Sail.Forms.Store
import ZesuExec.Sail.Forms.Branch
import ZesuExec.Sail.Forms.Jump

/-!
# Simulation of the compressed forms (programme plan S34 step 1)

`sail_stepC_sim`: every `stepC` (`ZesuExec/Image.lean`) is a retiring Sail `try_step`. The Sail
model compiles `Zca` (`sail/PROVENANCE.md`), so `fetch` returns `F_RVC` for a parcel whose low bits
are not `11` (one 4-byte read at a 4-aligned `pc`, `Ziccif`; one 2-byte read at `pc ≡ 2 mod 4`,
which needs `misa.C`, `Configured.misa`), `run_hart_active`'s `F_RVC` arm decodes it with
`ext_decode_compressed`, writes `nextPC = pc + 2` and runs `execute`, which returns
`ExecuteAs` of the base instruction `decodeC` expands to; that base `execute` then runs from the
state `T s (pc - 2)` (`nextPC = pc + 2`) with the same contracts as the 4-byte forms.

Sections: the 2-byte fetch path; the `F_RVC` fetch selector; the `F_RVC` arm of
`run_hart_active`; the decoder (`decC_sound`); the generic step (`simC_of_exec`); the nine forms;
`sail_stepC_sim`.
-/

set_option linter.unusedSimpArgs false

namespace ZesuExec.SailLink

open BinaryFv.RiscV
open BinaryFv.RiscV.Sep
open PreSail
open LeanRV64DExecutable.Functions
open Register
open MemoryAccessType
open page_based_mem_type
open extension
open FetchBytes_Result
open FetchResult

/-! ## The 2-byte instruction fetch -/

private theorem runsExceptTLiftC {ε α β : Type} (action : SailM α)
    (next : α → ExceptT ε SailM β) (before middle after : State)
    (value : α) (result : Except ε β)
    (hAction : Runs action before middle value)
    (hNext : Runs (ExceptT.run (next value)) middle after result) :
    Runs (ExceptT.run (do
      let current ← liftM action
      next current)) before after result := by
  change Runs (ExceptT.run ((ExceptT.lift action) >>= next)) before after result
  have runEq : ExceptT.run ((ExceptT.lift action) >>= next) = (do
      let current ← action
      ExceptT.run (next current)) := by
    funext state
    change EStateM.bind (EStateM.map Except.ok action) (ExceptT.bindCont next) state =
      EStateM.bind action (fun current => ExceptT.run (next current)) state
    unfold EStateM.bind EStateM.map
    cases hAction' : action state <;> rfl
  rw [runEq]
  exact Runs.bind hAction hNext

private theorem runsExceptTBindC {ε α β : Type} (action : ExceptT ε SailM α)
    (next : α → ExceptT ε SailM β) (before middle after : State)
    (value : α) (result : Except ε β)
    (hAction : Runs (ExceptT.run action) before middle (.ok value))
    (hNext : Runs (ExceptT.run (next value)) middle after result) :
    Runs (ExceptT.run (action >>= next)) before after result := by
  have runEq : ExceptT.run (action >>= next) = (do
      let current ← ExceptT.run action
      match current with
      | .ok value => ExceptT.run (next value)
      | .error error => pure (.error error)) := by
    simp only [ExceptT.instMonad, Monad.toBind, ExceptT.bind, ExceptT.run, ExceptT.mk,
      EStateM.instMonad]
    rfl
  rw [runEq]
  exact Runs.bind hAction hNext

private theorem runsSailMERunOfOkC {α : Type} (action : SailME α α)
    (before after : State) (result : α)
    (hAction : Runs (ExceptT.run action) before after (.ok result)) :
    Runs (Sail.SailME.run action) before after result := by
  unfold Runs at hAction
  unfold EStateM.run at hAction
  unfold Runs Sail.SailME.run PreSail.PreSailME.run
  change EStateM.bind (ExceptT.run action) _ before = EStateM.Result.ok result after
  unfold EStateM.bind
  dsimp
  rw [hAction]
  rfl

/-- The PMA lookup grants an executable 2-byte fetch at `pc`. -/
def Fetch2PmaAllows (state : State) (pc : BitVec 64) : Prop :=
  ∃ (regions : List PMA_Region) (region : PMA_Region),
    state.regs.get? pma_regions = some regions ∧
      matching_pma_region regions (physaddr.Physaddr pc) 2 = some region ∧
        region.attributes.executable = true

theorem pmaCheck_fetch2_allowed (state : State) (pc : BitVec 64)
    (allowed : Fetch2PmaAllows state pc)
    (aligned : is_aligned_paddr (physaddr.Physaddr pc) 2 = true) :
    Runs (pmaCheck (physaddr.Physaddr pc) 2 (InstructionFetch ()) PBMT_PMA false)
      state state none := by
  rcases allowed with ⟨regions, region, regionsRead, matching, executable⟩
  unfold Runs
  simp [pmaCheck, PreSail.readReg, EStateM.run, Bind.bind, Pure.pure, Functor.map,
    EStateM.bind, EStateM.get, EStateM.pure,
    EStateM.instMonad, EStateM.instMonadStateOf, instMonadStateOfMonadStateOf,
    MonadState.get, MonadStateOf.get, EStateM.instMonadExceptOfOfBacktrackable, getThe,
    LeanRV64DExecutable.Functions.not,
    override_PMA, regionsRead, matching, executable, aligned]

/-- The generated 2-byte Machine instruction fetch reads `b1 ++ b0`. -/
theorem fetch_bytes2_run (state : State) (pc mstatusBits : BitVec 64) (b0 b1 : BitVec 8)
    (mstatusRead : state.regs.get? mstatus = some mstatusBits)
    (privilegeRead : state.regs.get? cur_privilege = some .Machine)
    (pmaAllowed : Fetch2PmaAllows state pc)
    (aligned : is_aligned_paddr (physaddr.Physaddr pc) 2 = true)
    (h0 : state.mem.get? pc.toNat = some b0) (h1 : state.mem.get? (pc.toNat + 1) = some b1) :
    Runs (fetch_bytes pc pc 2) state state (.FetchBytes_Success (leWord [b0, b1])) := by
  have hmem : ∀ (i : Nat) (h : i < [b0, b1].length),
      state.mem.get? (pc.toNat + i) = some [b0, b1][i] := by
    intro i h
    match i, h with
    | 0, _ => simpa using h0
    | 1, _ => simpa using h1
  have hPhys : Runs (phys_access_check (InstructionFetch ()) .PBMT_PMA .Machine
      (physaddr.Physaddr pc) 2 false) state state none := by
    unfold phys_access_check
    simp only [pmpCheck_machine_of_disabled]
    exact Runs.bind (pmaCheck_fetch2_allowed state pc pmaAllowed aligned) rfl
  have hChecked : Runs (checked_mem_read (InstructionFetch ()) .PBMT_PMA .Machine
      (physaddr.Physaddr pc) [b0, b1].length false false false false) state state
      (.Ok (leWord [b0, b1], default_meta)) := by
    unfold checked_mem_read
    refine Runs.bind hPhys ?_
    simp only [within_mmio_readable_false, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (read_kind_of_flags_plain_run state) ?_
    refine Runs.bind (read_ram_plain_run state pc [b0, b1] hmem) ?_
    rfl
  have hRead : Runs (mem_read (InstructionFetch ()) .PBMT_PMA (physaddr.Physaddr pc) 2
      false false false) state state (.Ok (leWord [b0, b1])) := by
    unfold mem_read
    refine Runs.bind (readReg_run state mstatus mstatusBits mstatusRead) ?_
    refine Runs.bind (readReg_run state cur_privilege .Machine privilegeRead) ?_
    refine Runs.bind (show Runs (effectivePrivilege (InstructionFetch ()) mstatusBits .Machine)
      state state .Machine from rfl) ?_
    unfold mem_read_priv
    refine Runs.bind (value := .Ok (leWord [b0, b1], default_meta)) ?_ (by rfl)
    unfold mem_read_priv_meta
    simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Runs.bind hChecked rfl
  have hTranslation : Runs (translateAddr (virtaddr.Virtaddr pc) (InstructionFetch ())) state state
      (.Ok (physaddr.Physaddr pc, .PBMT_PMA, init_ext_ptw)) :=
    translateAddr_machine_instructionFetch_run state pc mstatusBits mstatusRead privilegeRead
  unfold fetch_bytes
  simp only [ext_fetch_check_pc]
  apply runsSailMERunOfOkC
  refine runsExceptTBindC (action := pure ()) (next := ?_)
    (before := state) (middle := state) (after := state)
    (value := ())
    (result := (.ok (FetchBytes_Result.FetchBytes_Success (leWord [b0, b1])) :
      Except (Sail.Error exception ⊕ FetchBytes_Result 2) (FetchBytes_Result 2))) (by rfl) ?_
  refine runsExceptTBindC (action := do
      let translated ← liftM (translateAddr (virtaddr.Virtaddr pc) (InstructionFetch ()))
      match translated with
      | .Err (error, _) => Sail.SailME.throw (.FetchBytes_Exception error)
      | .Ok (paddr, pbmt, _) => pure (paddr, pbmt)) (next := ?_)
    (before := state) (middle := state) (after := state)
    (value := (physaddr.Physaddr pc, .PBMT_PMA))
    (result := (.ok (FetchBytes_Result.FetchBytes_Success (leWord [b0, b1])) :
      Except (Sail.Error exception ⊕ FetchBytes_Result 2) (FetchBytes_Result 2))) ?_ ?_
  · refine runsExceptTLiftC
      (action := translateAddr (virtaddr.Virtaddr pc) (InstructionFetch ())) (next := ?_)
      (before := state) (middle := state) (after := state)
      (value := (.Ok (physaddr.Physaddr pc, .PBMT_PMA, init_ext_ptw) :
        Sail.Result (physaddr × page_based_mem_type × Unit) (ExceptionType × Unit)))
      (result := (.ok (physaddr.Physaddr pc, .PBMT_PMA) :
        Except (Sail.Error exception ⊕ FetchBytes_Result 2) (physaddr × page_based_mem_type)))
      hTranslation ?_
    rfl
  · refine runsExceptTLiftC
      (action := mem_read (InstructionFetch ()) .PBMT_PMA (physaddr.Physaddr pc) 2 false false
        false)
      (next := ?_) (before := state) (middle := state) (after := state)
      (value := .Ok (leWord [b0, b1]))
      (result := (.ok (FetchBytes_Result.FetchBytes_Success (leWord [b0, b1])) :
        Except (Sail.Error exception ⊕ FetchBytes_Result 2) (FetchBytes_Result 2))) hRead ?_
    rfl

/-! ## The `F_RVC` fetch selector -/

/-- At a 4-aligned `pc` the fetch reads 4 bytes (`Ziccif`) and returns the low parcel when it is
compressed. -/
theorem fetch_rvc4 (state : State) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8)
    (platform : FetchBasePlatform state pc)
    (rvc : isRVC (Sail.BitVec.extractLsb (fetchWord b0 b1 b2 b3) 15 0) = true)
    (fetchBytes : FetchBytesBaseContract state pc b0 b1 b2 b3) :
    Runs (fetch ()) state state (.F_RVC (Sail.BitVec.extractLsb (fetchWord b0 b1 b2 b3) 15 0)) := by
  rcases platform with ⟨misaBits, mstatusBits, pcRead, misaRead, mstatusRead, privilegeRead,
    pcLow0, pcLow1, alignedVaddr, alignedPaddr, pmaAllows⟩
  have hFetchBytes : Runs (fetch_bytes pc pc 4) state state
      (.FetchBytes_Success (fetchWord b0 b1 b2 b3)) := fetchBytes
  have hReadPc : Runs (Sail.readReg PC) state state pc := readReg_run state PC pc pcRead
  have hZca : Runs (currentlyEnabled Ext_Zca) state state (_get_Misa_C misaBits == 1#1) :=
    currentlyEnabledZca_run state misaBits misaRead
  have hZiccif : Runs (currentlyEnabled Ext_Ziccif) state state true := by
    unfold Runs currentlyEnabled hartSupports
    rfl
  let r := FetchResult.F_RVC (Sail.BitVec.extractLsb (fetchWord b0 b1 b2 b3) 15 0)
  unfold fetch
  simp [get_config_rvfi, ext_fetch_check_pc]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := currentlyEnabled Ext_Zca) (next := ?_)
    (before := state) (middle := state) (after := state) (value := (_get_Misa_C misaBits == 1#1))
    (result := r) hZca ?_
  simp [pcLow0, pcLow1]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := currentlyEnabled Ext_Ziccif) (next := ?_)
    (before := state) (middle := state) (after := state) (value := true) (result := r) hZiccif ?_
  simp [alignedVaddr]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := fetch_bytes pc pc 4) (next := ?_)
    (before := state) (middle := state) (after := state)
    (value := .FetchBytes_Success (fetchWord b0 b1 b2 b3)) (result := r) hFetchBytes ?_
  simp [rvc, r]
  unfold Runs Sail.SailME.run PreSail.PreSailME.run
  simp

/-- At `pc ≡ 2 mod 4` (`Zca` enabled by `misa.C`) the fetch reads 2 bytes and returns them when
they are a compressed parcel. -/
theorem fetch_rvc2 (state : State) (pc misaBits mstatusBits : BitVec 64) (b0 b1 : BitVec 8)
    (pcRead : state.regs.get? PC = some pc) (misaRead : state.regs.get? misa = some misaBits)
    (misaC : _get_Misa_C misaBits = 1#1)
    (mstatusRead : state.regs.get? mstatus = some mstatusBits)
    (privilegeRead : state.regs.get? cur_privilege = some .Machine)
    (half : pc.toNat % 4 = 2) (pmaAllowed : Fetch2PmaAllows state pc)
    (h0 : state.mem.get? pc.toNat = some b0) (h1 : state.mem.get? (pc.toNat + 1) = some b1)
    (rvc : isRVC (leWord [b0, b1]) = true) :
    Runs (fetch ()) state state (.F_RVC (leWord [b0, b1])) := by
  have hReadPc : Runs (Sail.readReg PC) state state pc := readReg_run state PC pc pcRead
  have hZca : Runs (currentlyEnabled Ext_Zca) state state (_get_Misa_C misaBits == 1#1) :=
    currentlyEnabledZca_run state misaBits misaRead
  have hZiccif : Runs (currentlyEnabled Ext_Ziccif) state state true := by
    unfold Runs currentlyEnabled hartSupports
    rfl
  have aligned2 : is_aligned_paddr (physaddr.Physaddr pc) 2 = true := by
    unfold is_aligned_paddr
    simp only
    change (((pc.toNat : Int).tmod 2) == 0) = true
    have h : (pc.toNat : Int).tmod 2 = 0 := congrArg Int.ofNat (show pc.toNat % 2 = 0 by omega)
    simp [h]
  have notAligned4 : is_aligned_vaddr (virtaddr.Virtaddr pc) 4 = false := by
    unfold is_aligned_vaddr
    simp only
    change (((pc.toNat : Int).tmod 4) == 0) = false
    have h : (pc.toNat : Int).tmod 4 = 2 := congrArg Int.ofNat half
    simp [h]
  have low0 : Sail.BitVec.access pc 0 = 0#1 := by
    simp [Sail.BitVec.access, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
      show pc.toNat % 2 = 0 by omega]
  have low1 : Sail.BitVec.access pc 1 = 1#1 := by
    simp [Sail.BitVec.access, BitVec.getElem_eq_testBit_toNat, Nat.testBit,
      show pc.toNat >>> 1 % 2 = 1 by rw [Nat.shiftRight_eq_div_pow]; omega]
  have hFetchBytes := fetch_bytes2_run state pc mstatusBits b0 b1 mstatusRead privilegeRead
    pmaAllowed aligned2 h0 h1
  let r := FetchResult.F_RVC (leWord [b0, b1])
  unfold fetch
  simp [get_config_rvfi, ext_fetch_check_pc]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := currentlyEnabled Ext_Zca) (next := ?_)
    (before := state) (middle := state) (after := state) (value := (_get_Misa_C misaBits == 1#1))
    (result := r) hZca ?_
  simp [low0, low1, misaC]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := currentlyEnabled Ext_Ziccif) (next := ?_)
    (before := state) (middle := state) (after := state) (value := true) (result := r) hZiccif ?_
  simp [notAligned4]
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := state) (value := pc) (result := r) hReadPc ?_
  refine runsFetchSailMELift (action := fetch_bytes pc pc 2) (next := ?_)
    (before := state) (middle := state) (after := state)
    (value := .FetchBytes_Success (leWord [b0, b1])) (result := r) hFetchBytes ?_
  simp [rvc, r]
  unfold Runs Sail.SailME.run PreSail.PreSailME.run
  simp

/-! ## The `F_RVC` arm of `run_hart_active` -/

/-- The state after the `F_RVC` arm writes `nextPC = pc + 2`. -/
abbrev NextC (state : State) (pc : BitVec 64) : State :=
  { state with regs := state.regs.insert nextPC (Sail.BitVec.addInt pc 2) }

/-- The `F_RVC` arm with `Zca` enabled: decode, `nextPC = pc + 2`, the compressed `execute`
redirects (`ExecuteAs`) to a base instruction, which retires. -/
theorem runHartActiveRVC (stepNo : Nat) (state afterExec : State) (pc : BitVec 64)
    (h : BitVec 16) (ci inst : instruction)
    (privilegeRead : state.regs.get? cur_privilege = some .Machine)
    (hFetch : Runs (fetch ()) state state (.F_RVC h))
    (hDecode : Runs (ext_decode_compressed h) state state ci)
    (hZca : Runs (currentlyEnabled Ext_Zca) state state true)
    (pcRead : state.regs.get? PC = some pc)
    (hRedirect : Runs (execute ci) (NextC state pc) (NextC state pc) (.ExecuteAs inst))
    (hExec : Runs (execute inst) (NextC state pc) afterExec (.Retire_Success ())) :
    Runs (run_hart_active stepNo) state afterExec
      (.Step_Execute (.Retire_Success (), zero_extend (m := 32) h)) := by
  have hReadPrivilege : Runs (Sail.readReg cur_privilege) state state .Machine :=
    readReg_run state cur_privilege .Machine privilegeRead
  have hReadPc : Runs (Sail.readReg PC) state state pc := readReg_run state PC pc pcRead
  let r : Step := .Step_Execute (.Retire_Success (), zero_extend (m := 32) h)
  unfold run_hart_active
  refine runsSailMELift (action := Sail.readReg cur_privilege) (next := ?_)
    (before := state) (middle := state) (after := afterExec) (value := .Machine)
    (result := r) hReadPrivilege ?_
  simp [dispatchInterrupt, ext_fetch_hook, get_config_print_instr]
  refine runsSailMELift (action := fetch ()) (next := ?_)
    (before := state) (middle := state) (after := afterExec) (value := .F_RVC h)
    (result := r) hFetch ?_
  simp only
  refine runsSailMELift (action := ext_decode_compressed h) (next := ?_)
    (before := state) (middle := state) (after := afterExec) (value := ci)
    (result := r) hDecode ?_
  refine runsSailMELift (action := currentlyEnabled Ext_Zca) (next := ?_)
    (before := state) (middle := state) (after := afterExec) (value := true)
    (result := r) hZca ?_
  simp only [↓reduceIte]
  refine runsSailMELift (action := Sail.readReg PC) (next := ?_)
    (before := state) (middle := state) (after := afterExec) (value := pc)
    (result := r) hReadPc ?_
  refine runsSailMELift (action := Sail.writeReg nextPC (Sail.BitVec.addInt pc 2)) (next := ?_)
    (before := state) (middle := NextC state pc) (after := afterExec) (value := PUnit.unit)
    (result := r) (writeReg_run state nextPC _) ?_
  refine runsSailMELift (action := execute ci) (next := ?_)
    (before := NextC state pc) (middle := NextC state pc) (after := afterExec)
    (value := .ExecuteAs inst) (result := r) hRedirect ?_
  refine runsSailMELift (action := execute inst) (next := ?_)
    (before := NextC state pc) (middle := afterExec) (after := afterExec)
    (value := .Retire_Success ()) (result := r) hExec ?_
  rfl

/-! ## The compressed decoder -/

/-- A field `[lo, lo + n)` of a parcel, in the form the decoder simp set produces. -/
theorem fld16_of_field {w : BitVec 16} {lo n c : Nat} (h : Decode.field w.toNat lo n = c) :
    BitVec.ofNat n (w.toNat / 2 ^ lo) = BitVec.ofNat n c := by
  apply BitVec.eq_of_toNat_eq; simp [Decode.field] at h; simp [← h]

/-- The opcode field (bits 0–1) of a parcel, in the form the decoder simp set produces. -/
theorem opc16_of_field {w : BitVec 16} {c : Nat} (h : Decode.field w.toNat 0 2 = c) :
    BitVec.setWidth 2 w = BitVec.ofNat 2 c := by
  apply BitVec.eq_of_toNat_eq; simp [Decode.field] at h; simp [← h]

/-- A field that differs from a constant. -/
theorem ne16_of_field {w : BitVec 16} {lo n c : Nat} (h : Decode.field w.toNat lo n ≠ c)
    (hc : c < 2 ^ n) : BitVec.ofNat n (w.toNat / 2 ^ lo) ≠ BitVec.ofNat n c := by
  intro e; apply h
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
  simpa [Decode.field] using this

theorem regidx_bne (a b : BitVec 5) : (regidx.Regidx a != regidx.Regidx b) = (a != b) := rfl

set_option hygiene false in
/-- Runs the generated compressed decoder on a parcel whose fixed fields are hypotheses
`Decode.field w.toNat lo n = c` (or `≠ c`), with `misa` read from `hc`: every field test of the
clause chain becomes linear arithmetic on `w.toNat`, decided by `omega` (as the discharger of
`if_pos` / `if_neg`), and the decoded instruction is compared field by field. -/
macro "decC_tac" : tactic =>
  `(tactic| (
    obtain ⟨mi, hmisa, _, _, hmc⟩ := hc.misa
    have hw := w.isLt
    simp only [Decode.field, Nat.reducePow] at *
    unfold Runs ext_decode_compressed
    simp (disch := omega) [encdec_compressed_backwards, currentlyEnabled, hartSupports,
      PreSail.readReg, EStateM.run, Bind.bind, Pure.pure, EStateM.bind, EStateM.get, EStateM.pure,
      EStateM.instMonad, EStateM.instMonadStateOf, instMonadStateOfMonadStateOf,
      EStateM.instMonadExceptOfOfBacktrackable, getThe, MonadState.get, MonadStateOf.get,
      extractLsb_field, encdec_reg_backwards_eq,
      encdec_reg_backwards_matches, encdec_creg_backwards_matches, encdec_creg_backwards,
      zreg, sp, zero_extend, Sail.BitVec.zeroExtend, regidx_bne, bne_iff_ne, ne_eq,
      LeanRV64DExecutable.Functions.base_E_enabled, LeanRV64DExecutable.Functions.not,
      LeanRV64DExecutable.Functions.xlen, Nat.div_div_eq_div_mul, hmisa, hmc,
      BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, toNat_append_add,
      rg, Decode.reg, Decode.field, if_pos, if_neg]
    all_goals (repeat rw [toNat_append_add])
    all_goals (simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega)))

section decC
variable (w : BitVec 16) {st : State} (hc : Configured st)
include hc

local notation "F " a:max b:max => Decode.field (BitVec.toNat w) a b

theorem decC_addi4spn (hop : F 0 2 = 0) (hf3 : F 13 3 = 0)
    (hnz : F 7 4 * 16 + F 11 2 * 4 + F 5 1 * 2 + F 6 1 ≠ 0) :
    Runs (ext_decode_compressed w) st st
      (.C_ADDI4SPN (.Cregidx (BitVec.ofNat 3 (F 2 3)),
        BitVec.ofNat 8 (F 7 4 * 16 + F 11 2 * 4 + F 5 1 * 2 + F 6 1))) := by
  -- the appended 8-bit immediate as a number, for `omega` (the decoder simp set leaves it as an
  -- append of `BitVec.ofNat` pieces, an atom to `omega`)
  have hX : (BitVec.ofNat 4 (w.toNat / 128) ++ BitVec.ofNat 2 (w.toNat / 2048) ++
      BitVec.ofNat 1 (w.toNat / 32) ++ BitVec.ofNat 1 (w.toNat / 64)).toNat =
      F 7 4 * 16 + F 11 2 * 4 + F 5 1 * 2 + F 6 1 := by
    simp only [toNat_append_add, BitVec.toNat_ofNat, Decode.field]; omega
  decC_tac

theorem decC_addi (hop : F 0 2 = 1) (hf3 : F 13 3 = 0) (hrd : F 7 5 ≠ 0) :
    Runs (ext_decode_compressed w) st st
      (.C_ADDI (BitVec.ofNat 6 (F 12 1 * 32 + F 2 5), rg (Decode.reg w.toNat 7))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3; have := ne16_of_field hrd (by decide)
  decC_tac

theorem decC_li (hop : F 0 2 = 1) (hf3 : F 13 3 = 2) :
    Runs (ext_decode_compressed w) st st
      (.C_LI (BitVec.ofNat 6 (F 12 1 * 32 + F 2 5), rg (Decode.reg w.toNat 7))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3
  decC_tac

theorem decC_beqz (hop : F 0 2 = 1) (hf3 : F 13 3 = 6) :
    Runs (ext_decode_compressed w) st st
      (.C_BEQZ (BitVec.ofNat 8 (F 12 1 * 128 + F 10 2 * 4 + F 5 2 * 32 + F 3 2 + F 2 1 * 16),
        .Cregidx (BitVec.ofNat 3 (F 7 3)))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3
  decC_tac

theorem decC_slli (hop : F 0 2 = 2) (hf3 : F 13 3 = 0) :
    Runs (ext_decode_compressed w) st st
      (.C_SLLI (BitVec.ofNat 6 (F 12 1 * 32 + F 2 5), rg (Decode.reg w.toNat 7))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3
  decC_tac

theorem decC_ldsp (hop : F 0 2 = 2) (hf3 : F 13 3 = 3) (hrd : F 7 5 ≠ 0) :
    Runs (ext_decode_compressed w) st st
      (.C_LDSP (BitVec.ofNat 6 (F 12 1 * 4 + F 5 2 + F 2 3 * 8), rg (Decode.reg w.toNat 7))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3; have := ne16_of_field hrd (by decide)
  decC_tac

set_option maxHeartbeats 400000 in
theorem decC_jr (hop : F 0 2 = 2) (hf3 : F 13 3 = 4) (h12 : F 12 1 = 0) (hrs2 : F 2 5 = 0)
    (hrd : F 7 5 ≠ 0) :
    Runs (ext_decode_compressed w) st st (.C_JR (rg (Decode.reg w.toNat 7))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3; have := fld16_of_field h12
  have := fld16_of_field hrs2; have := ne16_of_field hrd (by decide)
  decC_tac

set_option maxHeartbeats 400000 in
theorem decC_add (hop : F 0 2 = 2) (hf3 : F 13 3 = 4) (h12 : F 12 1 = 1) (hrs2 : F 2 5 ≠ 0) :
    Runs (ext_decode_compressed w) st st
      (.C_ADD (rg (Decode.reg w.toNat 7), rg (Decode.reg w.toNat 2))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3; have := fld16_of_field h12
  have := ne16_of_field hrs2 (by decide)
  decC_tac

theorem decC_sdsp (hop : F 0 2 = 2) (hf3 : F 13 3 = 7) :
    Runs (ext_decode_compressed w) st st
      (.C_SDSP (BitVec.ofNat 6 (F 10 3 + F 7 3 * 8), rg (Decode.reg w.toNat 2))) := by
  have := opc16_of_field hop; have := fld16_of_field hf3
  decC_tac

end decC

/-! ## `execute` of a compressed form is `ExecuteAs` of its expansion -/

section exC
variable (st : State)

/-- A compressed register `x(8 + r)`. -/
theorem creg_rg {r : BitVec 3} {rd : Fin 32} (h : rd.val = 8 + r.toNat) :
    creg2reg_idx (.Cregidx r) = rg rd := by
  simp only [creg2reg_idx, rg, zero_extend, Sail.BitVec.zeroExtend, regidx.Regidx.injEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_append_add, h]
  have := r.isLt
  simp <;> omega

theorem zreg_rg : zreg = rg 0 := rfl
theorem sp_rg : sp = rg 2 := rfl

theorem exC_addi4spn (r : BitVec 3) (nz : BitVec 8) (rd : Fin 32) (imm : BitVec 12)
    (hrd : rd.val = 8 + r.toNat) (himm : imm.toNat = 4 * nz.toNat) :
    Runs (execute (.C_ADDI4SPN (.Cregidx r, nz))) st st (.ExecuteAs (toSail (.addi rd 2 imm))) := by
  rw [show execute (.C_ADDI4SPN (.Cregidx r, nz)) = pure (execute_C_ADDI4SPN (.Cregidx r) nz)
    from rfl]
  have e : execute_C_ADDI4SPN (.Cregidx r) nz = .ExecuteAs (toSail (.addi rd 2 imm)) := by
    simp only [execute_C_ADDI4SPN, toSail, creg_rg hrd, sp_rg, ExecutionResult.ExecuteAs.injEq,
      instruction.ITYPE.injEq, Prod.mk.injEq, and_true]
    apply BitVec.eq_of_toNat_eq; rw [himm]; repeat rw [toNat_append_add]
    have := nz.isLt; simp; omega
  rw [e]; rfl

theorem exC_addi (imm : BitVec 6) (rd : Fin 32) :
    Runs (execute (.C_ADDI (imm, rg rd))) st st
      (.ExecuteAs (toSail (.addi rd rd (imm.signExtend 12)))) := by
  rw [show execute (.C_ADDI (imm, rg rd)) = pure (execute_C_ADDI imm (rg rd)) from rfl]
  simp only [execute_C_ADDI, toSail, sign_extend_eq]
  rfl

theorem exC_li (imm : BitVec 6) (rd : Fin 32) :
    Runs (execute (.C_LI (imm, rg rd))) st st
      (.ExecuteAs (toSail (.addi rd 0 (imm.signExtend 12)))) := by
  rw [show execute (.C_LI (imm, rg rd)) = pure (execute_C_LI imm (rg rd)) from rfl]
  simp only [execute_C_LI, toSail, sign_extend_eq, zreg_rg]
  rfl

theorem exC_beqz (imm : BitVec 8) (r : BitVec 3) (rs : Fin 32) (off : BitVec 13)
    (hrs : rs.val = 8 + r.toNat) (hoff : off = (BitVec.ofNat 9 (2 * imm.toNat)).signExtend 13) :
    Runs (execute (.C_BEQZ (imm, .Cregidx r))) st st
      (.ExecuteAs (toSail (.beq rs 0 off))) := by
  rw [show execute (.C_BEQZ (imm, .Cregidx r)) = pure (execute_C_BEQZ imm (.Cregidx r)) from rfl]
  have e : execute_C_BEQZ imm (.Cregidx r) = .ExecuteAs (toSail (.beq rs 0 off)) := by
    simp only [execute_C_BEQZ, toSail, zreg_rg, creg_rg hrs, ExecutionResult.ExecuteAs.injEq,
      instruction.BTYPE.injEq, Prod.mk.injEq, and_true, hoff, sign_extend, Sail.BitVec.signExtend]
    apply congrArg (BitVec.signExtend 13)
    apply BitVec.eq_of_toNat_eq; rw [toNat_append_add]
    have := imm.isLt; simp; omega
  rw [e]; rfl

theorem exC_slli (sh : BitVec 6) (rd : Fin 32) :
    Runs (execute (.C_SLLI (sh, rg rd))) st st (.ExecuteAs (toSail (.slli rd rd sh))) := by
  rw [show execute (.C_SLLI (sh, rg rd)) = pure (execute_C_SLLI sh (rg rd)) from rfl]
  rfl

theorem exC_ldsp (u : BitVec 6) (rd : Fin 32) (imm : BitVec 12) (himm : imm.toNat = 8 * u.toNat) :
    Runs (execute (.C_LDSP (u, rg rd))) st st (.ExecuteAs (toSail (.ld rd 2 imm))) := by
  rw [show execute (.C_LDSP (u, rg rd)) = pure (execute_C_LDSP u (rg rd)) from rfl]
  have hi : zero_extend (m := 12) (u ++ 0b000#3) = imm := by
    apply BitVec.eq_of_toNat_eq; rw [himm]
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_append_add]
    have := u.isLt; simp; omega
  simp only [execute_C_LDSP, toSail, sp_rg, hi]
  rfl

theorem exC_jr (rs : Fin 32) :
    Runs (execute (.C_JR (rg rs))) st st (.ExecuteAs (toSail (.jalr 0 rs 0))) := by
  rw [show execute (.C_JR (rg rs)) = pure (execute_C_JR (rg rs)) from rfl]
  rfl

theorem exC_add (rd rs2 : Fin 32) :
    Runs (execute (.C_ADD (rg rd, rg rs2))) st st (.ExecuteAs (toSail (.add rd rd rs2))) := by
  rw [show execute (.C_ADD (rg rd, rg rs2)) = pure (execute_C_ADD (rg rd) (rg rs2)) from rfl]
  rfl

theorem exC_sdsp (u : BitVec 6) (rs2 : Fin 32) (imm : BitVec 12) (himm : imm.toNat = 8 * u.toNat) :
    Runs (execute (.C_SDSP (u, rg rs2))) st st (.ExecuteAs (toSail (.sd 2 rs2 imm))) := by
  rw [show execute (.C_SDSP (u, rg rs2)) = pure (execute_C_SDSP u (rg rs2)) from rfl]
  have hi : zero_extend (m := 12) (u ++ 0b000#3) = imm := by
    apply BitVec.eq_of_toNat_eq; rw [himm]
    simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_append_add]
    have := u.isLt; simp; omega
  simp only [execute_C_SDSP, toSail, sp_rg, hi]
  rfl

end exC

set_option hygiene false in
/-- A side condition of `decC_*` / `exC_*` from the field facts of a `decodeC` branch. -/
macro "decC_side" : tactic =>
  `(tactic| (simp only [Decode.reg, Decode.field, BitVec.toNat_ofNat, Fin.val_mk, Nat.reducePow,
    Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.div_one] at *; omega))

/-- `imm = k * u` on the numbers of two `BitVec.ofNat`s whose arguments are in range (`omega` alone
does not find it through the `% 2 ^ m` of the two `toNat`s). -/
theorem toNat_ofNat_scale {X Y k n m : Nat} (h : X = k * Y) (hY : Y < 2 ^ n) (hX : X < 2 ^ m) :
    (BitVec.ofNat m X).toNat = k * (BitVec.ofNat n Y).toNat := by
  subst h; simp [Nat.mod_eq_of_lt hY, Nat.mod_eq_of_lt hX]

/-- **Decoder soundness, compressed forms.** A parcel `decodeC` expands to `i` is decoded by Sail
to a compressed instruction whose `execute` redirects to `toSail i`. -/
theorem decC_sound {h : Nat} {i : Instr} (hd : decodeC h = some i) {st : State}
    (hc : Configured st) :
    ∃ ci, Runs (ext_decode_compressed (BitVec.ofNat 16 h)) st st ci ∧
      ∀ st', Runs (execute ci) st' st' (.ExecuteAs (toSail i)) := by
  have hlt : h < 65536 := by
    unfold decodeC at hd; split at hd
    · assumption
    · cases hd
  obtain ⟨w, rfl⟩ : ∃ w : BitVec 16, h = w.toNat :=
    ⟨BitVec.ofNat 16 h, by simp [Nat.mod_eq_of_lt hlt]⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold decodeC at hd
  simp only [w.isLt, if_true] at hd
  repeat' split at hd
  all_goals (try (cases hd; done))
  all_goals
    cases hd
    first
    | exact ⟨_, decC_addi4spn w hc (by decC_side) (by decC_side) (by decC_side),
        fun st' => exC_addi4spn st' _ _ _ _ (by decC_side)
          (toNat_ofNat_scale (by decC_side) (by decC_side) (by decC_side))⟩
    | exact ⟨_, decC_addi w hc (by decC_side) (by decC_side) (by decC_side),
        fun st' => exC_addi st' _ _⟩
    | exact ⟨_, decC_li w hc (by decC_side) (by decC_side), fun st' => exC_li st' _ _⟩
    | exact ⟨_, decC_beqz w hc (by decC_side) (by decC_side),
        fun st' => exC_beqz st' _ _ _ _ (by decC_side) (by congr 2; decC_side)⟩
    | exact ⟨_, decC_slli w hc (by decC_side) (by decC_side), fun st' => exC_slli st' _ _⟩
    | exact ⟨_, decC_ldsp w hc (by decC_side) (by decC_side) (by decC_side),
        fun st' => exC_ldsp st' _ _ _
          (toNat_ofNat_scale (by decC_side) (by decC_side) (by decC_side))⟩
    | exact ⟨_, decC_jr w hc (by decC_side) (by decC_side) (by decC_side) (by decC_side)
        (by decC_side), fun st' => exC_jr st' _⟩
    | exact ⟨_, decC_add w hc (by decC_side) (by decC_side) (by decC_side) (by decC_side),
        fun st' => exC_add st' _ _⟩
    | exact ⟨_, decC_sdsp w hc (by decC_side) (by decC_side),
        fun st' => exC_sdsp st' _ _ _
          (toNat_ofNat_scale (by decC_side) (by decC_side) (by decC_side))⟩

/-! ## The generic compressed step -/

section simC
variable {img : Image} {m m' : Machine} {s : State}

/-- A byte of the image's code (at least 3 bytes above `.text`'s start, so that the word holding it
is in `.text`) is in Sail's memory. -/
theorem textByte_mem (hR : Rel img m s) {a b : Nat} (hb : img.textByte? a = some b)
    (hlo : Layout.textLo + 3 ≤ a) (hhi : a < Layout.textHi) :
    s.mem.get? a = some (BitVec.ofNat 8 b) ∧ b < 256 := by
  obtain ⟨seg, hseg, hsb⟩ := List.exists_of_findSome?_eq_some hb
  unfold Seg.byte? at hsb
  split at hsb
  · rename_i hle
    simp only [Option.map_eq_some_iff] at hsb
    obtain ⟨wd, hwd, rfl⟩ := hsb
    have hc := hR.code seg hseg _ wd hwd (by omega) (by omega)
      ((a - seg.base) % 4) (Nat.mod_lt _ (by decide))
    rw [show seg.base + 4 * ((a - seg.base) / 4) + (a - seg.base) % 4 = a by omega] at hc
    refine ⟨?_, Nat.mod_lt _ (by decide)⟩
    rw [hc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  · cases hsb

/-- The two bytes of the parcel at `pc`. -/
theorem half_mem (hR : Rel img m s) {pc h : Nat} (hh : img.half? pc = some h)
    (hlo : Layout.textLo + 3 ≤ pc) (hhi : pc + 1 < Layout.textHi) :
    ∃ b0 b1 : BitVec 8, s.mem.get? pc = some b0 ∧ s.mem.get? (pc + 1) = some b1 ∧
      h = b0.toNat + 256 * b1.toNat := by
  unfold Image.half? at hh
  split at hh
  · rename_i x0 x1 h0 h1
    cases hh
    obtain ⟨m0, l0⟩ := textByte_mem hR h0 hlo (by omega)
    obtain ⟨m1, l1⟩ := textByte_mem hR h1 (by omega) hhi
    exact ⟨_, _, m0, m1, by simp [Nat.mod_eq_of_lt l0, Nat.mod_eq_of_lt l1]⟩
  · cases hh

/-- A parcel `decodeC` accepts is 16 bits wide and compressed (low bits not `11`). -/
theorem decodeC_low {h : Nat} {i : Instr} (hd : decodeC h = some i) : h < 65536 ∧ h % 4 ≠ 3 := by
  unfold decodeC at hd
  split at hd
  · rename_i hlt
    refine ⟨hlt, fun h3 => ?_⟩
    have hop : Decode.field h 0 2 = 3 := by simp only [Decode.field]; omega
    simp [hop] at hd
  · cases hd

theorem isRVC_of_low {h : Nat} (h3 : h % 4 ≠ 3) : isRVC (BitVec.ofNat 16 h) = true := by
  simp only [isRVC, extractLsb_field, LeanRV64DExecutable.Functions.not]
  have : (BitVec.ofNat (1 - 0 + 1) ((BitVec.ofNat 16 h).toNat / 2 ^ 0)) ≠ 0b11#2 := by
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  simpa using this

theorem parcel4 {b0 b1 b2 b3 : BitVec 8} :
    Sail.BitVec.extractLsb (fetchWord b0 b1 b2 b3) 15 0 =
      BitVec.ofNat 16 (b0.toNat + 256 * b1.toNat) := by
  rw [extractLsb_field]; apply BitVec.eq_of_toNat_eq
  simp only [fetchWord, toNat_append_add, BitVec.toNat_ofNat]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  omega

theorem parcel2 {b0 b1 : BitVec 8} :
    (leWord [b0, b1] : BitVec 16) = BitVec.ofNat 16 (b0.toNat + 256 * b1.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_leWord]
  have := b0.isLt; have := b1.isLt
  simp [leNat]; omega

/-- The `F_RVC` arm hands the base `execute` the state `T s (pc - 2)`: `nextPC = pc + 2`. -/
theorem T_sub2 (s : State) (pc : BitVec 64) : T s (pc - 2) = NextC (Inc s) pc := by
  have : Sail.BitVec.addInt (pc - 2) 4 = Sail.BitVec.addInt pc 2 := by
    simp only [Sail.BitVec.addInt]; bv_omega
  simp only [T, coreControlFlowNextState, NextC, this]

/-- The compressed fetch: the parcel at `m.pc` expands (`decodeC`) to `i`, and Sail runs `i`'s
`execute` from `T s (m.pc - 2)`. -/
theorem fetchedC {h : Nat} {i : Instr} (hR : Rel img m s)
    (hpc : Layout.textLo + 4 ≤ m.pc.toNat ∧ m.pc.toNat + 4 ≤ Layout.textHi ∧ m.pc.toNat % 2 = 0)
    (hfe : img.fetchable m.pc.toNat = true) (hh : img.half? m.pc.toNat = some h)
    (hd : decodeC h = some i) (n : Nat) : Fetched s (m.pc - 2) i n := by
  intro a hexec
  rw [T_sub2] at hexec
  obtain ⟨hlt, h3⟩ := decodeC_low hd
  obtain ⟨misaB, hmisa, _, _, hmc⟩ := hR.conf.misa
  obtain ⟨mstB, hmst, _⟩ := hR.conf.mstatus
  have misaInc : (Inc s).regs.get? misa = some misaB := by rw [Inc_get? (by decide)]; exact hmisa
  have mstInc : (Inc s).regs.get? mstatus = some mstB := by rw [Inc_get? (by decide)]; exact hmst
  have privInc : (Inc s).regs.get? cur_privilege = some .Machine := by
    rw [Inc_get? (by decide)]; exact hR.conf.privilege
  have pcInc : (Inc s).regs.get? PC = some m.pc := by rw [Inc_get? (by decide)]; exact hR.pc
  have pmaInc : (Inc s).regs.get? pma_regions = some zesuPmaRegions := by
    rw [Inc_get? (by decide)]; exact hR.conf.pma
  have hconfInc : Configured (Inc s) :=
    Configured.of_agree hR.conf (fun r _ _ _ h4 _ => Inc_get? h4)
      (by obtain ⟨retired, hret⟩ := hR.conf.instret
          exact ⟨retired, by rw [Inc_get? (by decide)]; exact hret⟩)
  obtain ⟨ci, hdec, hredir⟩ := decC_sound hd hconfInc
  have hZca : Runs (currentlyEnabled Ext_Zca) (Inc s) (Inc s) true := by
    have := currentlyEnabledZca_run (Inc s) misaB misaInc
    rw [hmc] at this; exact this
  have hrange := hpc
  simp only [Layout.textLo, Layout.textHi] at hrange
  obtain ⟨b0, b1, m0, m1, hb⟩ := half_mem hR hh (by omega) (by omega)
  have hFetch : Runs (fetch ()) (Inc s) (Inc s) (.F_RVC (BitVec.ofNat 16 h)) := by
    rw [hb]
    by_cases h4 : m.pc.toNat % 4 = 0
    · simp only [Image.fetchable, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        h4, not_true_eq_false, false_or, Option.isSome_iff_exists] at hfe
      obtain ⟨h2, hh2⟩ := hfe.2
      obtain ⟨b2, b3, m2, m3, -⟩ := half_mem hR hh2 (by omega) (by omega)
      have bytes : FetchBytesAt (Inc s) m.pc b0 b1 b2 b3 := ⟨m0, m1, m2, m3⟩
      have platform : FetchBasePlatform (Inc s) m.pc :=
        fetchBasePlatform_of_offPC pcInc (fetchBasePlatformOffPC_of_reads misaInc mstInc privInc h4
          (fetchPmaAllows_of_region pmaInc (matching_rom m.pc 4 (by decide) (by omega)) rfl))
      have := fetch_rvc4 (Inc s) m.pc b0 b1 b2 b3 platform
        (by rw [parcel4]; exact isRVC_of_low (by omega))
        (fetch_bytes_machine_instructionFetch_fetch_word_run (Inc s) m.pc b0 b1 b2 b3 platform
          bytes)
      rwa [parcel4] at this
    · have := fetch_rvc2 (Inc s) m.pc misaB mstB b0 b1 pcInc misaInc hmc mstInc privInc
        (by omega) ⟨_, _, pmaInc, matching_rom m.pc 2 (by decide) (by omega), rfl⟩ m0 m1
        (by rw [parcel2]; exact isRVC_of_low (by omega))
      rwa [parcel2] at this
  exact ⟨_, runHartActiveRVC n (Inc s) a m.pc _ ci (toSail i) privInc hFetch hdec hZca pcInc
    (hredir _) hexec⟩

theorem pc2 (p : BitVec 64) : p + 2 = p - 2 + 4 := by bv_omega

theorem advance2_setReg (rd : Fin 32) (v : Word) :
    (m.setReg rd v).advance2 = { m.setReg rd v with pc := m.pc - 2 + 4 } := by
  unfold Machine.advance2 Machine.setReg; split <;> simp only [pc2]

/-! ## The nine forms

Each `simC_<base>` is the 4-byte form's `_at` theorem run from `T s (m.pc - 2)`: the base
instruction `decodeC` expands a parcel to, with the successor and link `pc + 2`
(`Machine.execC`). -/

theorem simC_addi {rd rs1 : Fin 32} {imm : BitVec 12} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.addi rd rs1 imm) n) (hs : m.execC (.addi rd rs1 imm) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Option.some.injEq] at hs
  subst hs; rw [advance2_setReg]
  refine sim_wreg_at hR hF ?_
  change Runs (execute_ITYPE imm (rg rs1) (rg rd) .ADDI) _ _ _
  refine execute_ITYPE_run _ _ imm _ _ .ADDI (m.reg rs1)
    (rX_rg_run (RegsAgree.T (m := m) hR.regs _) rs1) ?_
  simpa [iTypeResult, sign_extend_eq] using wX_rg_run (T s (m.pc - 2)) rd (m.reg rs1 + Machine.sx imm)

theorem simC_slli {rd rs1 : Fin 32} {sh : BitVec 6} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.slli rd rs1 sh) n) (hs : m.execC (.slli rd rs1 sh) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Option.some.injEq] at hs
  subst hs; rw [advance2_setReg]
  refine sim_wreg_at hR hF ?_
  change Runs (execute_SHIFTIOP sh (rg rs1) (rg rd) .SLLI) _ _ _
  refine execute_SHIFTIOP_run _ _ sh _ _ .SLLI (m.reg rs1)
    (rX_rg_run (RegsAgree.T (m := m) hR.regs _) rs1) ?_
  rw [shiftI_slli]; exact wX_rg_run _ rd _

theorem simC_add {rd rs1 rs2 : Fin 32} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.add rd rs1 rs2) n) (hs : m.execC (.add rd rs1 rs2) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Option.some.injEq] at hs
  subst hs; rw [advance2_setReg]
  refine sim_wreg_at hR hF ?_
  have hag := RegsAgree.T (m := m) hR.regs (m.pc - 2)
  change Runs (execute_RTYPE (rg rs2) (rg rs1) (rg rd) .ADD) _ _ _
  refine execute_RTYPE_run _ _ _ _ _ .ADD (m.reg rs1) (m.reg rs2) (rX_rg_run hag rs1)
    (rX_rg_run hag rs2) ?_
  rw [rType_add]; exact wX_rg_run _ rd _

theorem simC_ld {rd rs1 : Fin 32} {imm : BitVec 12} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.ld rd rs1 imm) n) (hs : m.execC (.ld rd rs1 imm) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Option.map_eq_some_iff] at hs
  obtain ⟨v, hl, rfl⟩ := hs
  rw [advance2_setReg]; exact sim_ld_at hR hF hl

theorem simC_sd {rs1 rs2 : Fin 32} {imm : BitVec 12} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.sd rs1 rs2 imm) n) (hs : m.execC (.sd rs1 rs2 imm) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Option.map_eq_some_iff] at hs
  obtain ⟨m1, hst, rfl⟩ := hs
  unfold Machine.store at hst
  split at hst
  · rename_i hc
    cases hst
    have := sim_sd_at hR hF hc.1
    rwa [← pc2] at this
  · cases hst

theorem simC_beq {rs1 rs2 : Fin 32} {imm : BitVec 13} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.beq rs1 rs2 imm) n) (hs : m.execC (.beq rs1 rs2 imm) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  have hcond := bTypeTaken_run (RegsAgree.T (m := m) hR.regs (m.pc - 2)) rs1 rs2 .BEQ
  simp only at hcond
  simp only [Machine.execC] at hs
  generalize hc : (m.reg rs1 == m.reg rs2) = c at hs hcond
  cases c
  · simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hs
    subst hs
    have := sim_wreg_at (rd := ⟨0, by decide⟩) (v := 0) hR hF
      (execute_BTYPE_notTaken_run _ imm _ _ .BEQ hcond)
    rwa [Machine.setReg_zero, ← pc2] at this
  · simp only [if_true, Machine.jumpTo] at hs
    split at hs
    · rename_i hal
      simp only [Option.some.injEq] at hs
      subst hs
      obtain ⟨z, hz⟩ := T_zca hR (m.pc - 2)
      have := sim_ctl_at (rd := ⟨0, by decide⟩) (link := 0) (t := m.pc + Machine.sx imm) hR hF
        (execute_BTYPE_taken_run _ imm _ _ .BEQ m.pc hcond (T_pc hR _)
          (jump_aligned hal).1 (jump_aligned hal).2 z hz)
      rwa [Machine.setReg_zero] at this
    · cases hs

theorem simC_jalr {rd rs1 : Fin 32} {imm : BitVec 12} {n : Nat} (hR : Rel img m s)
    (hF : Fetched s (m.pc - 2) (.jalr rd rs1 imm) n) (hs : m.execC (.jalr rd rs1 imm) = some m') :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  simp only [Machine.execC, Machine.jumpTo] at hs
  split at hs
  · rename_i hal
    simp only [Option.some.injEq] at hs
    subst hs
    obtain ⟨z, hz⟩ := T_zca hR (m.pc - 2)
    have hal1 := (jump_aligned hal).2
    rw [access1_and_not1] at hal1
    rw [pc2]
    refine sim_ctl_at hR hF ?_
    change Runs (execute_JALR imm (rg rs1) (rg rd)) _ _ _
    have key := execute_JALR_run (T s (m.pc - 2))
      (setX (J s (m.pc - 2) (Sail.BitVec.update (m.reg rs1 + sign_extend (m := 64) imm) 0 0#1)) rd
        (m.pc - 2 + 4))
      imm (rg rs1) (rg rd) (m.pc - 2 + 4) (m.reg rs1) (get_next_pc_run _ _ (T_nextPC s _))
      (rX_rg_run (RegsAgree.T (m := m) hR.regs _) rs1) hal1 z hz (wX_rg_run _ rd _)
    rw [update0_eq] at key
    exact key
  · cases hs

end simC

/-- **`sail_stepC_sim`.** Every compressed step of the machine model is a retiring Sail
`try_step`. -/
theorem sail_stepC_sim {img : Image} {m m' : Machine} {s : State} (hR : Rel img m s)
    (hs : stepC img m = some m') (n : Nat) :
    ∃ s', Runs (try_step n false) s s' false ∧ Rel img m' s' := by
  unfold stepC at hs
  split at hs
  · rename_i hg
    obtain ⟨hlo, hhi, h2, hfe⟩ := hg
    split at hs
    · rename_i h hh
      split at hs
      · rename_i i hd
        have hF := fetchedC hR ⟨hlo, hhi, h2⟩ hfe hh hd n
        cases i
        case addi => exact simC_addi hR hF hs
        case slli => exact simC_slli hR hF hs
        case add => exact simC_add hR hF hs
        case ld => exact simC_ld hR hF hs
        case sd => exact simC_sd hR hF hs
        case beq => exact simC_beq hR hF hs
        case jalr => exact simC_jalr hR hF hs
        all_goals (revert hs; simp [Machine.execC])
      · cases hs
    · cases hs
  · cases hs

end ZesuExec.SailLink
