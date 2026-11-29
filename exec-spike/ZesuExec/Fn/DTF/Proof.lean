import ZesuExec.Fn.DTF.Reach
import ZesuExec.Fn.DTF.NonVacuous
import ZesuExec.Fn.DTF.Snaps

/-!
# DTF assembled (programme plan S7): `dtf_spec : Spec zesuImage 0x8000050c bound Pre Post`

`DTF.reach` (`Reach.lean`, `zesu_assemble DTF` with no open item) at the entry cut: the assertion
is `Pre` of the entry machine (`AEntry`), the budget `K + 256 · len` (`budgetOf`, the entry's
`rest` length in `a4`), at most `bound` since the payload lies in the input buffer or RAM.
Registered beside it (contract rule): `pre_nonvacuous` (`NonVacuous.lean`) and `post_snapshot`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

/-- The entry's constant budget and 256 instructions per payload byte of at most `2^30`. -/
def bound : Nat := 34359750741 + 256 * 2 ^ 30

/-- The payload of a `Pre` machine has at most `2^30` bytes. -/
theorem len_le {A : AllocContract zesuImage} {g : Params} {m : Machine} (hpre : Pre A g m) :
    (m.reg 14).toNat ≤ 2 ^ 30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, harea, -⟩ := hpre
  unfold TX.InputArea at harea
  rcases harea with ⟨h1, h2⟩ | h
  · simp only [Layout.inputLo, Layout.inputHi] at h1 h2; omega
  · simp only [RamRange, Layout.ramLo, Layout.ramHi] at h; omega

/-- DTF meets its contract for any allocator meeting `AllocContract`. -/
theorem dtf_spec_of (A : AllocContract zesuImage) (g : Params) :
    Spec zesuImage entry bound (Pre A g) (Post A g) :=
  fun m hpc hpre => (DTF.reach (mkCut (table[0]!)) (List.mem_map_of_mem
    (targetOf_spec (pc := entry) (d' := table[0]!) rfl).1)
    ⟨A, g, m⟩ m (by
      show (if (table[0]!).pc = entry then AEntry else ACut (table[0]!)) ⟨A, g, m⟩ m
      rw [if_pos (by decide)]
      exact ⟨rfl, hpc, hpre⟩)).mono (by
      show (budgetAt (table[0]!).pc).1 + 256 * restLen (table[0]!) ⟨A, g, m⟩ m +
        innerOf ⟨A, g, m⟩ m (budgetAt (table[0]!).pc).2 ≤ bound
      rw [show budgetAt (table[0]!).pc = (34359750741, .none) from rfl]
      unfold restLen
      rw [show (table[0]!).rest.find? (·.len) = some ⟨.reg 14, true, 0⟩ by decide]
      simp only [innerOf, Loc.word]
      have := len_le hpre
      unfold bound
      rw [show (Fin.ofNat 32 14 : Fin 32) = 14 from rfl]
      omega) fun _ h => h

/-- DTF meets its contract over the proved allocator. -/
theorem dtf_spec (g : Params) :
    Spec zesuImage entry bound (Pre Alloc.contract g) (Post Alloc.contract g) :=
  dtf_spec_of Alloc.contract g

/-- Contract rule (b): DTF's `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/DTF`
(`tools/snap_post.py --kind dtf`), evaluated by `decide`. -/
theorem post_snapshot : snaps.all dtfOk = true := by decide +kernel

end ZesuExec.Fn.DTF
