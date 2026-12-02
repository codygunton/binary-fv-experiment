import ZesuExec.Fn.Entry.Runs
import ZesuExec.Fn.Entry.Lemmas

/-!
# The entry chain to the call of `root.guestMain` (plan S19, over any image: S38.5)

`start_call_image : Spec image entry 32 StartPre GuestCall`: the 32 instructions of `_start`,
`_zisk_main` and `root.main` up to `root.guestMain`'s entry (`Runs.lean`); the machine at the call
is `callM R M` for the start registers `R` and memory `M`. `start_call_of`: the same over any
image that contains `image`. `start_spec_of`: `Contract img`, the chain composed with any contract
of `guestMain` over `img`. `Final.lean` states both at `zesuImage`.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

theorem callM_same (R : Fin 32 → Word) (M : Word → Option Byte) :
    SameOutside Written ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ (callM R M) := by
  intro a h
  unfold Written callSp stackTop bumpAddr at h
  simp only [callM]
  simp (disch := first | decide | omega) only [writeBytes_out]

macro "frame_tac" : tactic => `(tactic| (
  rw [rd_eq (by decide) (by decide)]
  simp only [callM, callSp, bumpAddr, Nat.reduceAdd]
  simp (disch := decide) only [readBytes_write_miss, readBytes_write_hit, Option.map_some,
    ofBytesLE_bytes8]
  try simp [Machine.reg, initArray, zmainRet, startRet, bumpLo, bumpHi]))

macro "reg_tac" : tactic => `(tactic| (
  simp only [Machine.reg, callM, upd_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Fin.val_eq_zero_iff]
  decide))

theorem guest_call (R : Fin 32 → Word) (M : Word → Option Byte)
    (hpre : StartPre ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩) : GuestCall ⟨R, (BitVec.ofNat 64 (addr% _start)), M⟩ (callM R M) := by
  have hP : Pres M := hpre.2.1
  have hsame := callM_same R M
  have hne : ∀ i k : Fin 32, 18 ≤ i.val → k.val < 18 → (i = k) = False :=
    fun i k hi hk => eq_false fun h => by subst h; omega
  refine ⟨by simp [callM, guestMainEntry], by reg_tac, by reg_tac, by reg_tac, by reg_tac,
    by reg_tac, fun i h1 h2 => ?_, ⟨by frame_tac, by frame_tac⟩,
    ⟨by frame_tac, by frame_tac, by frame_tac, by frame_tac⟩, ⟨by frame_tac, by frame_tac⟩, hsame,
    ?_, init_of_arena (arena_elf hpre.2.2 hsame) init_elfM⟩
  · simp only [Machine.reg, callM, upd_apply, hne i 1 h1 (by decide), hne i 2 h1 (by decide),
      hne i 3 h1 (by decide), hne i 8 h1 (by decide), hne i 9 h1 (by decide),
      hne i 10 h1 (by decide), hne i 11 h1 (by decide), hne i 12 h1 (by decide),
      hne i 13 h1 (by decide), if_false]
  · exact pres_write (pres_write (pres_write (pres_write (pres_write (pres_write (pres_write
      (pres_write hP)))))))

/-- The chain over the function's image: from ZisK's start state at the ELF entry point, the
machine reaches `root.guestMain`'s entry within 32 instructions, in the state `GuestCall`. -/
theorem start_call_image : Spec image entry 32 StartPre GuestCall := by
  intro m hpc hpre
  obtain ⟨R, pc, M⟩ := m
  have hpc' : pc = (BitVec.ofNat 64 (addr% _start)) := BitVec.eq_of_toNat_eq (by simpa [entry] using hpc)
  subst hpc'
  exact (run R M hpre.2.1).mono (Nat.le_refl _) fun m hm => hm ▸ guest_call R M hpre

/-- The chain over any image that contains the function's image. -/
theorem start_call_of (img : Image) (h : image.Sub img) : Spec img entry 32 StartPre GuestCall :=
  Spec.of_sub h start_call_image fun _ hp => hp

/-- `_start`'s contract over any image that contains its image: the chain composed with a
contract `hG` of `guestMain` whose precondition holds at the call (`hPre`). -/
theorem start_spec_of (img : Image) (h : image.Sub img) : Contract img :=
  fun hG hPre m0 hpc hpre => (start_call_of img h m0 hpc hpre).trans fun m hc =>
    (hG m hc.pc (hPre m0 m hpre hc)).mono (Nat.le_refl _) fun _ hp => ⟨m, hc, hp⟩

end ZesuExec.Fn.Entry
