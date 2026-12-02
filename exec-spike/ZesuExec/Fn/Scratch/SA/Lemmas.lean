import ZesuExec.Fn.Scratch.SA.Spec
import ZesuExec.Sym.Sound
import ZesuExec.Sym.Tactic

/-!
# Lemmas for `scratch_arena.alloc`

`alloc`'s own copies (programme plan S38.5: a function's lemmas are its own; it imports only
another function's `Spec.lean`) of the generic facts its plan shared with `scratch_arena.free`
and `remap` (`Fn/Scratch/Runs.lean`, `Vc.lean`) and the allocator (`Fn/Alloc/Lemmas.lean`): the
region `capR` and its placement, words read at constant offsets (`word_cst`), bytes a run leaves
alone (`written_only`), presence (`pres_of`), region placement (`disjoint_of_avoid`).
-/

namespace ZesuExec.Fn.Scratch.SA
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn

/-- The newest chunk's `cap` and `used` words. -/
def capR : Region := ⟨some 16, 1, true⟩

theorem wf_regions {env : Env} {S S' : SState} (h : Env.WF env S) (hr : S'.regions = S.regions) :
    Env.WF env S' where
  len := hr ▸ h.len
  disjoint := h.disjoint
  size r R s hR := h.size r R s (hr ▸ hR)
  align r R hR := h.align r R (hr ▸ hR)
  range r R hR := h.range r R (hr ▸ hR)

/-- A run from a state without writes changes only the bytes it wrote. -/
theorem written_only {env : Env} {S S' : SState} {m m' : Machine} (hm : Match env S m)
    (hS : S.mem = []) (hm' : Match env S' m') (hr : S'.regions = S.regions)
    (hso : SameOutside (InWritable env S) m m') :
    SameOutside (fun a => ∃ w ∈ S'.mem, ∃ j, w.off ≤ j ∧ j < w.off + w.n ∧
      a = env.base w.r + BitVec.ofNat 64 j) m m' := by
  intro a ha
  by_cases hw : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
    have hlt : r < S.regions.length := (List.getElem?_eq_some_iff.mp hR).1
    rw [hm'.mem r j (hr ▸ hlt) hj, hm.mem r j hlt hj, hS]
    congr 1
    unfold memByte
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro w hwm hc
      simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ha ⟨w, hwm, j, hc.1.2, hc.2, by rw [hc.1.1]⟩
  · exact hso a hw

theorem pres_of {env : Env} {S S' : SState} {m m' : Machine} (hm' : Match env S' m')
    (hr : S'.regions = S.regions) (hso : SameOutside (InWritable env S) m m') :
    ∀ a, (m.mem a).isSome → (m'.mem a).isSome := by
  intro a ha
  by_cases hw : InWritable env S a
  · obtain ⟨r, R, j, hR, -, hj, rfl⟩ := hw
    rw [hm'.mem r j (hr ▸ (List.getElem?_eq_some_iff.mp hR).1) hj]; rfl
  · rw [hso a hw]; exact ha

/-- Two ranges with no common address are disjoint. -/
theorem disjoint_of_avoid {b1 b2 : Word} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h : ∀ a, InRange b1 n1 a → ¬ InRange b2 n2 a) :
    Fn.Disjoint (b1, n1) (b2, n2) := by
  unfold Fn.Disjoint
  simp only
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  by_cases hle : b1.toNat ≤ b2.toNat
  · exact h b2 ⟨hle, by omega⟩ ⟨Nat.le_refl _, by omega⟩
  · exact h b1 ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩

theorem regionOk_cap {b : Word} (hlo : Layout.ramLo ≤ b.toNat) (hhi : b.toNat + 16 ≤ Layout.ramHi) :
    RegionOk ((b, 16), capR) := by
  refine ⟨by simp [capR], by simp [capR, Nat.mod_one], ?_⟩
  simp [capR, writable, inRange]; omega

theorem load_same {e m : Machine} (hm : m.mem = e.mem) (a : Word) (n : Nat) :
    m.load a n = e.load a n := by unfold Machine.load; rw [hm]

/-- The word a run reads at offset `off` of region `r` of an entry state, as the machine holds
it. -/
theorem word_cst {env : Env} {S : SState} {m : Machine} (hwf : Env.WF env S) (hm : Match env S m)
    {r off : Nat} {R : Region} (hR : S.regions[r]? = some R) (hb : off + 8 ≤ env.size r) :
    word m (env.base r + BitVec.ofNat 64 off) = (readConst S r off 8).eval env := by
  unfold word; rw [load_cst hwf hm hR hb]; rfl

theorem inRange_add {b : Word} {n j : Nat} (hb : b.toNat + n < 2 ^ 64) (hj : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; omega

end ZesuExec.Fn.Scratch.SA
