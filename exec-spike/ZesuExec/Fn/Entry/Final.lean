import ZesuExec.Fn.Entry.Proof
import ZesuExec.Image.All
import ZesuExec.Fn.Alloc.NonVacuous

/-!
# The entry chain at the global image (programme plan S38.5)

`start_call` and `start_spec`, the end theorems of plan S19 under their names and statements:
`start_call_of` and `start_spec_of` at `zesuImage` (`image_sub`, `Image/All.lean`).
`alloc_initM`: at the call of `guestMain` every allocator byte equals that of S13's non-vacuity
machine `Alloc.initM`.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

/-- The loaded bytes are `initM`'s on the allocator's range. -/
theorem rwByte_heapByte (n : Nat) : rwByte n = heapByte heapLo n := by
  unfold rwByte heapByte
  by_cases h : posAddr ≤ n ∧ n < posAddr + 16
  · rw [if_pos h, heapVars_eq _ (by omega)]
    by_cases h8 : n - posAddr < 8
    · rw [if_pos h8, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h8, if_neg (by omega), if_pos ⟨by unfold topAddr posAddr at *; omega,
        by unfold topAddr posAddr at *; omega⟩,
        show n - posAddr - 8 = n - topAddr by unfold topAddr posAddr; omega]
  · rw [if_neg h, if_neg (by omega), if_neg (by unfold topAddr posAddr at *; omega)]

/-- The allocator's bytes of a machine that agrees with a loaded `m0` outside `Written`. -/
theorem arena_initM {m0 m : Machine} (hl : ElfLoaded m0) (hs : SameOutside Written m0 m) :
    ∀ a, Arena a → m.mem a = initM.mem a := by
  intro a ha
  rw [arena_elf hl hs a ha]
  show some (rwByte a.toNat) = some (heapByte heapLo a.toNat)
  rw [rwByte_heapByte]

/-- S13's start-up state is the one the chain establishes: at the call of `guestMain` every
allocator byte equals that of `Alloc.initM`, the machine of `alloc_free_alloc`. -/
theorem alloc_initM {m0 m : Machine} (hpre : StartPre m0) (hc : GuestCall m0 m) :
    ∀ a, Arena a → m.mem a = initM.mem a :=
  arena_initM hpre.2.2 hc.same

/-- The chain: from ZisK's start state at the ELF entry point, the machine reaches
`root.guestMain`'s entry within 32 instructions, in the state `GuestCall`. -/
theorem start_call : Spec zesuImage entry 32 StartPre GuestCall := start_call_of zesuImage image_sub

/-- The top-level theorem of plan S19, `root.guestMain` its one assumed callee: for any contract
`hG` of `guestMain` whose precondition holds at the call (`hPre`), the program run from ZisK's
start state ends, within `32 + B` instructions, in a state `guestMain`'s `Post` relates to the
call state `GuestCall`. -/
theorem start_spec {Pre : Machine → Prop} {Post : Machine → Machine → Prop} {B : Nat}
    (hG : Spec zesuImage guestMainEntry B Pre Post)
    (hPre : ∀ m0 m, StartPre m0 → GuestCall m0 m → Pre m) :
    Spec zesuImage entry (32 + B) StartPre (fun m0 m' => ∃ m, GuestCall m0 m ∧ Post m m') :=
  start_spec_of zesuImage image_sub hG hPre

end ZesuExec.Fn.Entry
