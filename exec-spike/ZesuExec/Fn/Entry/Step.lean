import ZesuExec.Fn.Entry.Spec
import ZesuExec.Fn.SvcSteps
import ZesuExec.Sym.SmartLemmas

/-!
# One instruction at a time (plan S19)

`stp f`: one instruction of the entry chain at the literal `pc` of the fetch lemma `f`, over any
image (`reach_lit`). `Pres`: every RAM byte of a memory present; stores into RAM keep it.
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

/-- Every RAM byte of `mem` present (`ZiskRam` of a machine with memory `mem`). -/
def Pres (mem : Word → Option Byte) : Prop :=
  ∀ a : Word, Layout.ramLo ≤ a.toNat → a.toNat < Layout.ramHi → (mem a).isSome

theorem writeBytes_isSome {mem : Word → Option Byte} {x : Word} (h : (mem x).isSome) :
    ∀ {a : Nat} {v : Word} {n : Nat}, (writeBytes mem a v n x).isSome
  | _, _, 0 => h
  | a, v, n + 1 => by
    simp only [writeBytes]
    split
    · rfl
    · exact writeBytes_isSome h

theorem pres_write {mem : Word → Option Byte} (h : Pres mem) {a : Nat} {v : Word} {n : Nat} :
    Pres (writeBytes mem a v n) := fun x h1 h2 => writeBytes_isSome (h x h1 h2)

theorem store_lit {R : Fin 32 → Word} {pc a v : Word} {M : Word → Option Byte} {n : Nat}
    (hP : Pres M) (hw : writable a.toNat n = true) :
    (⟨R, pc, M⟩ : Machine).store a n v = some ⟨R, pc, writeBytes M a.toNat v n⟩ := by
  have hw' : Layout.ramLo ≤ a.toNat ∧ a.toNat + n ≤ Layout.ramHi := by
    simpa [writable, inRange] using hw
  have hr : (readBytes M a.toNat n).isSome := readBytes_isSome_of fun t ht => by
    have hlt : a.toNat + t < 2 ^ 64 := by unfold Layout.ramHi at hw'; omega
    exact hP _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
  unfold Machine.store
  rw [if_pos ⟨hw, hr⟩]

/-- `regs` after writing `v` to `i`. -/
def upd (R : Fin 32 → Word) (i : Fin 32) (v : Word) : Fin 32 → Word :=
  fun j => if j = i then v else R j

theorem setReg_upd (m : Machine) (i : Fin 32) (v : Word) :
    m.setReg i v = if i.val = 0 then m else { m with regs := upd m.regs i v } := rfl

theorem upd_apply {R : Fin 32 → Word} {i j : Fin 32} {v : Word} :
    upd R i v j = if j = i then v else R j := rfl

theorem upd_same {R : Fin 32 → Word} {i : Fin 32} {v w : Word} :
    upd (upd R i v) i w = upd R i w := by
  funext j; simp only [upd]; split <;> rfl

theorem upd_swap {R : Fin 32 → Word} {i k : Fin 32} {v w : Word} (h : k < i) :
    upd (upd R i v) k w = upd (upd R k w) i v := by
  funext j; simp only [upd]
  by_cases hk : j = k
  · subst hk; rw [if_pos rfl, if_neg (Fin.ne_of_lt h), if_pos rfl]
  · rw [if_neg hk]; split <;> simp

theorem reach_lit {img : Image} {b pc : Nat} {Q : Machine → Prop} {R : Fin 32 → Word}
    {M : Word → Option Byte} {i : Instr} (hf : fetchI img pc = some i)
    (hmc : pc ≠ Layout.memcpyEntry ∧ pc < 2 ^ 64) (m' : Machine)
    (hx : (⟨R, BitVec.ofNat 64 pc, M⟩ : Machine).exec i = some m') (h : Reaches img b Q m') :
    Reaches img (b + 1) Q ⟨R, BitVec.ofNat 64 pc, M⟩ := by
  obtain ⟨k, m₂, hk, hr, hq⟩ := h
  have hpc : (BitVec.ofNat 64 pc).toNat = pc := by simp [Nat.mod_eq_of_lt hmc.2]
  have h1 : (BitVec.ofNat 64 pc).toNat ≠ Layout.memcpyEntry := by rw [hpc]; exact hmc.1
  have h2 : fetchI img (BitVec.ofNat 64 pc).toNat = some i := by rw [hpc]; exact hf
  exact ⟨1 + k, m₂, by omega, .step (next_exec (m := ⟨R, BitVec.ofNat 64 pc, M⟩) h1 h2 hx) hr, hq⟩

/-- One instruction at the literal `pc` of the fetch lemma `f`: the next machine is computed by
`simp` in stages (decode and registers; literal `BitVec` arithmetic; RAM stores; the `regs`
updates sorted by register) and then fixed by `rfl`. The stages are separate because one `simp`
call with every lemma builds a proof the kernel rejects (deep recursion). -/
macro "stp " f:ident : tactic => `(tactic| (
  refine reach_lit $f (by decide) ?_ ?_ ?_
  rotate_left
  · simp (config := { maxSteps := 4000000 }) only [Machine.exec, Machine.writeReg, setReg_upd,
      Machine.advance, Machine.sx, Machine.reg, Machine.jumpTo, Machine.storeFrom, Machine.branch,
      upd_apply, Fin.isValue, Fin.val_eq_zero_iff, Fin.reduceEq, ↓reduceIte]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) only [BitVec.reduceAppend,
      BitVec.reduceSignExtend, BitVec.reduceAdd, BitVec.reduceAnd, BitVec.reduceNot,
      BitVec.reduceULT, BitVec.reduceToNat, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      Bool.not_true, Bool.not_false]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 })
      (disch := first | decide | (repeat apply pres_write); assumption) only
      [store_lit]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) only [Option.map_some,
      Option.some.injEq, Machine.advance, BitVec.reduceAdd, BitVec.reduceToNat]
    simp (config := { failIfUnchanged := false, maxSteps := 4000000 }) (disch := decide) only
      [upd_same, upd_swap]
    rfl))

end ZesuExec.Fn.Entry
