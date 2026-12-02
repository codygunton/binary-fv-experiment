import ZesuExec.Fn.Entry.Sail
import ZesuExec.Top.Statement

/-!
# The entry chain meets `guestMain`'s contract (plan S35 step 4)

`guest_pre`: from the reset state `Top.ZiskStart inp`, the machine at the call of
`root.guestMain` (`GuestCall`, S19) satisfies `GuestMain.Pre inp`; this is `start_spec`'s
hypothesis `hPre` for the drafted contract. Every fact comes from `GuestCall` or, for memory the
chain does not write (`Written`: two stack frames and the two bump words), from the reset state.

`start_guestMain`: `_start` against `GuestMain.Contract P inp B`, its only hypothesis.
`zesuCorrect_of_guestMain`: `Top.ZesuCorrect P` follows from `guestMain`'s contract for every
input; the statement's one open obligation is that contract.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.SailLink ZesuExec.Sym ZesuExec.Fn ZesuExec.Fn.Alloc
  ZesuExec.Fn.GuestMain ZesuExec.Top

/-- An address outside the chain's two frames and the bump words. -/
theorem not_written {x : Nat} (hx : x < 2 ^ 64)
    (h : x < callSp ∨ (stackTop ≤ x ∧ x < bumpAddr) ∨ bumpAddr + 16 ≤ x) :
    ¬ Written (BitVec.ofNat 64 x) := by
  unfold Written
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  unfold callSp stackTop bumpAddr at *
  omega

/-- A load the chain's writes do not touch reads the start state. -/
theorem load_same {m0 m : Machine} (hs : SameOutside Written m0 m) {x n : Nat}
    (hx : x + n < 2 ^ 64) (h : ∀ t < n, ¬ Written (BitVec.ofNat 64 (x + t))) :
    m.load (BitVec.ofNat 64 x) n = m0.load (BitVec.ofNat 64 x) n := by
  unfold Machine.load
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), readBytes_congr fun t ht => hs _ (h t ht)]

theorem rodata_same {m0 m : Machine} (hs : SameOutside Written m0 m)
    (h : RodataLoaded zesuImage m0) : RodataLoaded zesuImage m := by
  intro a b hb
  have hr := zesu_rodata_range hb
  unfold Layout.rodataLo Layout.rodataHi at hr
  rw [hs _ (not_written (by omega) (by unfold callSp; omega))]
  exact h a b hb

theorem input_same {m0 m : Machine} (hs : SameOutside Written m0 m) {inp : List Byte}
    (h : InputAt inp m0) : InputAt inp m := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold inputDataAddr Layout.inputHi at h1
  refine ⟨h1, ?_, fun i hi => ?_⟩
  · unfold rd
    rw [load_same hs (by unfold inputLenAddr; omega) fun t ht =>
      not_written (by unfold inputLenAddr; omega) (by unfold inputLenAddr callSp; omega)]
    exact h2
  · have hw : ¬ Written (BitVec.ofNat 64 (inputDataAddr + i)) :=
      not_written (by unfold inputDataAddr; omega) (by unfold inputDataAddr callSp; omega)
    rw [BitVec.ofNat_add] at hw
    rw [hs _ hw]
    exact h3 i hi

/-- `_start`'s `hPre` for `guestMain`'s drafted contract. -/
theorem guest_pre {inp : List Byte} {m0 m : Machine} (hs : ZiskStart inp m0)
    (hc : GuestCall m0 m) : GuestMain.Pre inp m := by
  obtain ⟨⟨hboot, -, hl⟩, hro, hin⟩ := hs
  have hload : ∀ a : Word, bssLo ≤ a.toNat → a.toNat < heapTop → ¬ InBump a →
      m.mem a = some (rwByte a.toNat) := fun a h1 h2 hb => by
    rw [hc.same a ?_]
    · exact hl a h1 h2
    · simp only [InBump, Written, bssLo, stackTop, callSp, bumpAddr] at *; omega
  have hzero : ∀ x : Nat, bssLo ≤ x → x < heapTop → ¬ (bumpAddr ≤ x ∧ x < bumpAddr + 16) →
      ¬ (posAddr ≤ x ∧ x < posAddr + 16) → m.mem (BitVec.ofNat 64 x) = some 0 := fun x h1 h2 hb hp => by
    have hx : (BitVec.ofNat 64 x).toNat = x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold heapTop at h2; omega)]
    rw [hload _ (by rw [hx]; exact h1) (by rw [hx]; exact h2) (by unfold InBump; rw [hx]; exact hb),
      hx]
    unfold rwByte; rw [if_neg hp]
  refine ⟨rodata_same hc.same hro, hc.ram, ?_, input_same hc.same hin, hc.gp, ?_, ?_, hload,
    hc.bump, hc.alloc, ⟨?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · rw [load_same hc.same (by unfold Zisk.marchidAddr Zisk.csrAddr; omega) fun t ht =>
      not_written (by unfold Zisk.marchidAddr Zisk.csrAddr; omega)
        (by unfold Zisk.marchidAddr Zisk.csrAddr stackTop bumpAddr; omega)]
    exact hboot.1
  · rw [hc.sp]; decide
  · unfold RetAligned; rw [hc.ra]; decide
  · exact hzero _ (by decide) (by decide) (by decide) (by decide)
  · exact hzero _ (by unfold outSlot bssLo; omega) (by unfold outSlot heapTop; omega)
      (by unfold outSlot bumpAddr; omega) (by unfold outSlot posAddr; omega)
  · exact hzero _ (by unfold outPendingLen bssLo; omega) (by unfold outPendingLen heapTop; omega)
      (by unfold outPendingLen bumpAddr; omega) (by unfold outPendingLen posAddr; omega)

/-- `_start` with `guestMain`'s contract its only hypothesis: from the reset state with input
`inp`, the run ends, within `32 + B` instructions, in a state `guestMain`'s `Post` relates to the
call state. `hG` is `Contract P inp B` spelled out (`zesu-status` reads the `Spec` form). -/
theorem start_guestMain {P : Params} {inp : List Byte} {B : Nat}
    (hG : Spec zesuImage guestMainEntry B (GuestMain.Pre inp) (GuestMain.Post P inp)) :
    Spec zesuImage entry (32 + B) (ZiskStart inp)
      (fun m0 m' => ∃ m, GuestCall m0 m ∧ GuestMain.Post P inp m m') :=
  fun m0 hpc hs => (start_call m0 hpc hs.1).trans fun m hc =>
    (hG m hc.pc (guest_pre hs hc)).mono (Nat.le_refl _) fun _ hp => ⟨m, hc, hp⟩

/-- `start_guestMain` on the Sail RISC-V model. -/
theorem start_guestMain_sail {P : Params} {inp : List Byte} {B : Nat}
    (hG : Spec zesuImage guestMainEntry B (GuestMain.Pre inp) (GuestMain.Post P inp))
    {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s) (hpc : m.pc.toNat = entry)
    (hs : ZiskStart inp m) :
    SailReaches zesuImage (32 + B)
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ ∃ mc, GuestCall m mc ∧ GuestMain.Post P inp mc m') s :=
  sail_reaches h (start_guestMain hG m hpc hs)

theorem returns_mainRet {m0 m m' : Machine} (hc : GuestCall m0 m) (h : Returns m m') :
    m'.pc = BitVec.ofNat 64 mainRet := by
  rw [h.1, hc.ra]; decide

theorem published_start {m0 m m' : Machine} (hc : GuestCall m0 m) {out : List Byte}
    (h : Published out m m') : Published out m0 m' :=
  ⟨h.1, fun a h1 h2 => by
    rw [h.2 a h1 h2, hc.same a ?_]
    unfold Written; unfold Zisk.outputAddr callSp stackTop bumpAddr at *; omega⟩

/-- The outcome of the top statement from `guestMain`'s `Post` at the call. -/
theorem outcome_of_post {P : Params} {inp : List Byte} {m0 m m' : Machine} (hc : GuestCall m0 m)
    (h : GuestMain.Post P inp m m') : Outcome P inp m0 m' := by
  rcases h with ⟨hr, hok, hp⟩ | ⟨hf, ⟨hr, hok⟩ | ha⟩
  · exact .inl ⟨returns_mainRet hc hr, hok, published_start hc hp⟩
  · exact .inr ⟨hf, .inl ⟨returns_mainRet hc hr, hok⟩⟩
  · exact .inr ⟨hf, .inr ha⟩

/-- `Top.ZesuCorrect P` from `guestMain`'s contract for every input: the top statement's only
open obligation is that contract. -/
theorem zesuCorrect_of_guestMain {P : Params} (hG : ∀ inp, ∃ B, GuestMain.Contract P inp B) :
    ZesuCorrect P := by
  intro inp m s hR hpc hs
  obtain ⟨B, hB⟩ := hG inp
  exact ⟨32 + B, sail_reaches hR ((start_guestMain hB m hpc hs).mono (Nat.le_refl _)
    fun _ ⟨_, hc, hp⟩ => outcome_of_post hc hp)⟩

/-! ## The reset state exists for every input that fits ZisK's input region -/

/-- Input-region byte `n` holding `inp`: its length word, then its bytes, else 0. -/
def inputByte (inp : List Byte) (n : Nat) : Byte :=
  if inputLenAddr ≤ n ∧ n < inputLenAddr + 8 then
    byteOf (BitVec.ofNat 64 inp.length) (n - inputLenAddr)
  else inp.getD (n - inputDataAddr) 0

/-- `bootM` with the ELF's rodata and the input `inp` loaded. -/
def startM (inp : List Byte) : Machine where
  regs := bootM.regs
  pc := bootM.pc
  mem := fun a =>
    if Layout.ramLo ≤ a.toNat ∧ a.toNat < Layout.ramHi then some (bootByte a.toNat)
    else match zesuImage.rodataByte? a.toNat with
      | some b => some (BitVec.ofNat 8 b)
      | none => if Layout.inputLo ≤ a.toNat ∧ a.toNat < Layout.inputHi then
          some (inputByte inp a.toNat) else none

theorem startM_ram {inp : List Byte} {a : Word} (h1 : Layout.ramLo ≤ a.toNat)
    (h2 : a.toNat < Layout.ramHi) : (startM inp).mem a = bootM.mem a := by
  simp only [startM, bootM]; rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩]

theorem startM_input {inp : List Byte} {n : Nat} (h1 : Layout.inputLo ≤ n)
    (h2 : n < Layout.inputHi) : (startM inp).mem (BitVec.ofNat 64 n) = some (inputByte inp n) := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Layout.inputHi at h2; omega)]
  have hro : zesuImage.rodataByte? n = none := by
    cases h : zesuImage.rodataByte? n with
    | none => rfl
    | some b =>
      have := zesu_rodata_range h
      unfold Layout.rodataLo Layout.rodataHi at this; unfold Layout.inputLo at h1
      unfold Layout.inputHi at h2; omega
  have hr : ¬ (Layout.ramLo ≤ n ∧ n < Layout.ramHi) := by
    unfold Layout.ramLo; unfold Layout.inputHi at h2; omega
  simp only [startM, hn, if_neg hr, hro, if_pos (And.intro h1 h2)]

theorem startM_start (inp : List Byte) : StartPre (startM inp) := by
  refine ⟨⟨?_, rfl, rfl⟩, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · rw [← bootM_marchid]
    have hm : (BitVec.ofNat 64 Zisk.marchidAddr).toNat = Zisk.marchidAddr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Zisk.marchidAddr Zisk.csrAddr; omega)]
    have hx : ∀ t < 8, (BitVec.ofNat 64 (Zisk.marchidAddr + t)).toNat = Zisk.marchidAddr + t :=
      fun t ht => by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Zisk.marchidAddr Zisk.csrAddr; omega)]
    unfold Machine.load
    rw [hm, readBytes_congr fun t ht => startM_ram
      (by rw [hx t ht]; unfold Zisk.marchidAddr Zisk.csrAddr Layout.ramLo; omega)
      (by rw [hx t ht]; unfold Zisk.marchidAddr Zisk.csrAddr Layout.ramHi; omega)]
  · rw [startM_ram h1 h2]; simp only [bootM]; rw [if_pos ⟨h1, h2⟩]; rfl
  · unfold bssLo at h1; unfold heapTop at h2
    rw [startM_ram (by unfold Layout.ramLo; omega) (by unfold Layout.ramHi; omega)]
    simp only [bootM, bootByte]
    rw [if_pos ⟨by unfold Layout.ramLo; omega, by unfold Layout.ramHi; omega⟩,
      if_neg (by unfold Zisk.marchidAddr Zisk.csrAddr; omega)]

/-- The reset state of `Top.ZesuCorrect` exists for every input the input region holds. -/
theorem ziskStart_nonvacuous (inp : List Byte) (h : inputDataAddr + inp.length ≤ Layout.inputHi) :
    ∃ m : Machine, m.pc.toNat = entry ∧ ZiskStart inp m := by
  refine ⟨startM inp, show bootM.pc.toNat = entry by decide, startM_start inp, fun a b hb => ?_, h,
    ?_, fun i hi => ?_⟩
  · have hr := zesu_rodata_range hb
    unfold Layout.rodataLo Layout.rodataHi at hr
    simp only [startM]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      if_neg (by unfold Layout.ramLo; omega), hb]
  · have hr : readBytes (startM inp).mem inputLenAddr 8 =
        some (byteList (byteOf (BitVec.ofNat 64 inp.length)) 0 8) :=
      readBytes_of fun t ht => by
        rw [startM_input (by unfold inputLenAddr Layout.inputLo; omega)
          (by unfold inputLenAddr Layout.inputHi; omega)]
        unfold inputByte
        rw [if_pos ⟨by omega, by omega⟩, Nat.zero_add, Nat.add_sub_cancel_left]
    unfold rd Machine.load
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), if_pos (by decide), hr, Option.map_some,
      ofBytesLE_bytes8]
  · unfold inputDataAddr Layout.inputHi at h
    rw [← BitVec.ofNat_add, startM_input (by unfold inputDataAddr Layout.inputLo; omega)
      (by unfold inputDataAddr Layout.inputHi; omega)]
    unfold inputByte
    rw [if_neg (by unfold inputLenAddr inputDataAddr; omega), Nat.add_sub_cancel_left,
      ← List.getElem_eq_getD 0]

/-- Contract rule (a) for `guestMain`'s draft: its `Pre` holds at its entry for every input the
input region holds (the machine the entry chain reaches from `startM inp`). -/
theorem guest_pre_nonvacuous (inp : List Byte) (h : inputDataAddr + inp.length ≤ Layout.inputHi) :
    ∃ m : Machine, m.pc.toNat = guestMainEntry ∧ GuestMain.Pre inp m := by
  obtain ⟨m0, hpc, hs⟩ := ziskStart_nonvacuous inp h
  obtain ⟨_, m, _, _, hc⟩ := start_call m0 hpc hs.1
  exact ⟨m, hc.pc, guest_pre hs hc⟩

end ZesuExec.Fn.Entry
