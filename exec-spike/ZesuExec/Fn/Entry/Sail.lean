import ZesuExec.Fn.Entry.Final
import ZesuExec.Sail.Run

/-!
# The entry chain at the Sail level, and a start state (contract rule (a))

`start_sail`, `start_call_sail`: `sail_reaches` applied to `start_spec`, `start_call`. `pre_nonvacuous`: `bootM` (registers zero
except `a0 = INPUT_ADDR`, `a1 = OUTPUT_ADDR`; RAM present, `ARCH_ID_ZISK` at the `marchid` word,
the loaded ELF bytes on `[bssLo, heapTop)`, zero elsewhere) satisfies `StartPre`.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.SailLink ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

theorem start_sail {Pre : Machine → Prop} {Post : Machine → Machine → Prop} {B : Nat}
    (hG : Spec zesuImage guestMainEntry B Pre Post)
    (hPre : ∀ m0 m, StartPre m0 → GuestCall m0 m → Pre m) {m : Machine}
    {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s) (hpc : m.pc.toNat = entry)
    (hpre : StartPre m) :
    SailReaches zesuImage (32 + B)
      (fun s' => ∃ m', Rel zesuImage m' s' ∧ ∃ mc, GuestCall m mc ∧ Post mc m') s :=
  sail_reaches h (start_spec hG hPre m hpc hpre)

theorem start_call_sail {m : Machine} {s : BinaryFv.RiscV.State} (h : Rel zesuImage m s)
    (hpc : m.pc.toNat = entry) (hpre : StartPre m) :
    SailReaches zesuImage 32 (fun s' => ∃ m', Rel zesuImage m' s' ∧ GuestCall m m') s :=
  sail_reaches h (start_call m hpc hpre)

/-- RAM byte `n` of `bootM`. -/
def bootByte (n : Nat) : Byte :=
  if Zisk.marchidAddr ≤ n ∧ n < Zisk.marchidAddr + 8 then
    BitVec.ofNat 8 (Zisk.archId >>> (8 * (n - Zisk.marchidAddr)))
  else rwByte n

def bootM : Machine where
  regs := fun i => if i.val = 10 then BitVec.ofNat 64 Zisk.inputAddr
    else if i.val = 11 then BitVec.ofNat 64 Zisk.outputAddr else 0
  pc := BitVec.ofNat 64 entry
  mem := fun a => if Layout.ramLo ≤ a.toNat ∧ a.toNat < Layout.ramHi then some (bootByte a.toNat)
    else none

theorem bootM_marchid :
    bootM.load (BitVec.ofNat 64 Zisk.marchidAddr) 8 = some (BitVec.ofNat 64 Zisk.archId) := by
  have hr : readBytes bootM.mem Zisk.marchidAddr 8 =
      some (byteList (fun t => bootByte (Zisk.marchidAddr + t)) 0 8) :=
    readBytes_of fun t ht => by
      simp only [bootM]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Zisk.marchidAddr Zisk.csrAddr; omega), if_pos
        (by unfold Zisk.marchidAddr Zisk.csrAddr Layout.ramLo Layout.ramHi; omega), Nat.zero_add]
  unfold Machine.load
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), if_pos (by decide), hr]
  decide +kernel

/-- Contract rule (a): `bootM` is a start state. -/
theorem pre_nonvacuous : ∃ m : Machine, m.pc.toNat = entry ∧ StartPre m := by
  refine ⟨bootM, by decide, ⟨bootM_marchid, rfl, rfl⟩, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · simp only [bootM]; rw [if_pos ⟨h1, h2⟩]; rfl
  · unfold bssLo at h1; unfold heapTop at h2
    simp only [bootM, bootByte]
    rw [if_pos ⟨by unfold Layout.ramLo; omega, by unfold Layout.ramHi; omega⟩,
      if_neg (by unfold Zisk.marchidAddr Zisk.csrAddr; omega)]

end ZesuExec.Fn.Entry
