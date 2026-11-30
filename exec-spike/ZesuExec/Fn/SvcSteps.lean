import ZesuExec.Sym.Sound

/-!
# One `next` at a time: an ordinary instruction or a registry service step

For hand proofs of short functions over service steps (`memmove`, `memset`): `next_exec` takes
an instruction the decoder knows, `next_svc` a service step at a word it does not.
-/

namespace ZesuExec.Fn
open ZesuExec ZesuExec.Sym

theorem next_exec {img : Image} {m m' : Machine} {i : Instr}
    (hmc : m.pc.toNat ≠ Layout.memcpyEntry) (hf : fetchI img m.pc.toNat = some i)
    (hx : m.exec i = some m') : next img m = some (m', 1) := by
  simp [next, hmc, fetch_step rfl hf, hx]

theorem step_none {img : Image} {m : Machine} (hf : fetchI img m.pc.toNat = none) :
    step img m = none := by
  unfold fetchI at hf
  unfold step
  split at hf
  · rename_i hr
    rw [if_pos hr]
    split at hf
    · rename_i w hw; rw [hw]; simp only; rw [hf]
    · rename_i hw; rw [hw]
  · rename_i hr; rw [if_neg hr]

theorem next_svc {img : Image} {m : Machine} {e : SvcEffect}
    (hmc : m.pc.toNat ≠ Layout.memcpyEntry) (hf : fetchI img m.pc.toNat = none)
    (he : svc img m = some e) : next img m = some (e.apply m, e.cost) := by
  simp [next, hmc, step_none hf, he]

/-! ## Compressed steps (programme plan S34 step 1)

`cStep img pc` is the base instruction a compressed parcel at `pc` expands to, when `next` takes
it there: not `memcpy`'s entry, no 4-byte instruction, no service word, `stepC`'s guard. It and
`cStop` (no transition at all) depend on `pc` only, so `decide +kernel` evaluates them. -/

/-- No service word at `pc`: nothing is fetched there, or the word is not a `SYSTEM` instruction
(every service of the registry is a `csrrs` or `csrrsi`, opcode `0x73`). -/
def Svc.quiet (img : Image) (pc : Nat) : Bool :=
  match Svc.fetch img pc with
  | some w => Svc.opc w != 0x73
  | none => true

theorem svc_none_of_quiet {img : Image} {m : Machine} (h : Svc.quiet img m.pc.toNat = true) :
    svc img m = none := by
  unfold Svc.quiet at h
  split at h
  · rename_i w hw
    have hop : (Svc.opc w == 0x73) = false := by simpa using h
    have c1 : Svc.isCsrs w 0x813 = false := by simp [Svc.isCsrs, hop]
    have c2 : Svc.isCsrs w 0x816 = false := by simp [Svc.isCsrs, hop]
    have c3 : Svc.isCsrs w 0x805 = false := by simp [Svc.isCsrs, hop]
    have c4 : Svc.isCsrsi816 w = false := by simp [Svc.isCsrsi816, hop]
    have c5 : Svc.isMarchidRead w = false := by simp [Svc.isMarchidRead, hop]
    simp only [svc, csr813, csr816, csr805, csrF12, hw]
    split <;> simp_all
  · rename_i hw
    simp [svc, csr813, csr816, csr805, csrF12, hw]

def cStep (img : Image) (pc : Nat) : Option Instr :=
  if pc ≠ Layout.memcpyEntry ∧ fetchI img pc = none ∧ Svc.quiet img pc = true ∧
      Layout.textLo + 4 ≤ pc ∧ pc + 4 ≤ Layout.textHi ∧ pc % 2 = 0 ∧ img.fetchable pc = true then
    (img.half? pc).bind decodeC
  else none

theorem next_cStep {img : Image} {m : Machine} {i : Instr} (h : cStep img m.pc.toNat = some i) :
    next img m = (m.execC i).map (·, 1) := by
  unfold cStep at h
  split at h
  · rename_i hg
    obtain ⟨hmc, hf, hq, hg⟩ := hg
    have hc : stepC img m = m.execC i := by
      unfold stepC
      rw [if_pos hg]
      cases hh : img.half? m.pc.toNat with
      | none => simp [hh] at h
      | some c => simp only [hh, Option.bind_some] at h; simp only [h]
    simp [next, hmc, step_none hf, svc_none_of_quiet hq, hc]
  · cases h

/-- No transition at `pc`: not `memcpy`'s entry, no 4-byte instruction, no service word, and no
compressed parcel `decodeC` knows. -/
def cStop (img : Image) (pc : Nat) : Bool :=
  pc != Layout.memcpyEntry && fetchI img pc == none && Svc.quiet img pc &&
    (img.half? pc).bind decodeC == none

theorem next_cStop {img : Image} {m : Machine} (h : cStop img m.pc.toNat = true) :
    next img m = none := by
  simp only [cStop, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hmc, hf⟩, hq⟩, hd⟩ := h
  have hc : stepC img m = none := by
    unfold stepC
    split
    · cases hh : img.half? m.pc.toNat with
      | none => rfl
      | some c => simp only [hh, Option.bind_some] at hd; simp only [hd]
    · rfl
  simp [next, hmc, step_none hf, svc_none_of_quiet hq, hc]

end ZesuExec.Fn
