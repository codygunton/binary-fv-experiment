import ZesuExec.Fn.Scratch.RS.Spec
import ZesuExec.Sym.Sound
import ZesuExec.Sym.Tactic

/-!
# Lemmas for `scratch_arena.remap`

`remap`'s own copies (programme plan S38.5: a function's lemmas are its own; it imports only
another function's `Spec.lean`) of the generic facts its plan shared with `scratch_arena.free`
(`Fn/Scratch/Vc.lean`, `Runs.lean`) and the allocator (`Fn/Alloc/Runs.lean`, `Lemmas.lean`,
`AllocCuts.lean`): the regions `wordR`, `frameR`, `capR` and their placement, the cut
environments `envS`, words read at constant offsets (`word_cst`), bytes a run leaves alone
(`written_only`), and the return (`returns_S`, `ret_oblig_S`).
-/

namespace ZesuExec.Fn.Scratch.RS
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn

/-- An 8-byte word (`ctx.chunks`). -/
def wordR : Region := ⟨some 8, 1, true⟩
/-- The 16-byte frame below `sp`. -/
def frameR : Region := ⟨some 16, 16, true⟩
/-- The newest chunk's `cap` and `used` words. -/
def capR : Region := ⟨some 16, 1, true⟩

def envS (sh : Machine → Shape) (_ : Machine) (m : Machine) : Env := entryEnv m ((sh m).map (·.1))

theorem envS_var (sh : Machine → Shape) (e m : Machine) (i : Fin 32) :
    (envS sh e m).vars i.val = m.reg i := by simp [envS, entryEnv]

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

theorem notOne : BitVec.ofNat 64 18446744073709551614 = ~~~(1 : Word) := by decide

theorem reg_var {env : Env} {S : SState} {m' : Machine} (hm : Match env S m') (i : Fin 32)
    (h : S.reg i.val = .var i.val) : m'.reg i = env.vars i.val := by
  rw [← hm.regs i, h]; rfl

theorem regionOk_word {b : Word} (hlo : Layout.ramLo ≤ b.toNat) (hhi : b.toNat + 8 ≤ Layout.ramHi) :
    RegionOk ((b, 8), wordR) := by
  refine ⟨by simp [wordR], by simp [wordR, Nat.mod_one], ?_⟩
  simp [wordR, writable, inRange]; omega

theorem regionOk_cap {b : Word} (hlo : Layout.ramLo ≤ b.toNat) (hhi : b.toNat + 16 ≤ Layout.ramHi) :
    RegionOk ((b, 16), capR) := by
  refine ⟨by simp [capR], by simp [capR, Nat.mod_one], ?_⟩
  simp [capR, writable, inRange]; omega

theorem sp16 {m : Machine} (h : StackOk m 16) : (m.reg 2 - 16).toNat = (m.reg 2).toNat - 16 := by
  obtain ⟨-, hlo, -, -⟩ := h
  rw [BitVec.toNat_sub]; unfold Layout.ramLo at hlo; simp; omega

theorem regionOk_frame {m : Machine} (h : StackOk m 16) : RegionOk ((m.reg 2 - 16, 16), frameR) := by
  have hs := sp16 h
  obtain ⟨hal, hlo, hhi, -⟩ := h
  refine ⟨by simp [frameR], by simp [frameR]; omega, ?_⟩
  simp [frameR, writable, inRange]; unfold Layout.ramLo Layout.ramHi at *; omega

theorem stack_same {e m : Machine} (h : StackOk e 16) (h2 : m.reg 2 = e.reg 2)
    (hm : m.mem = e.mem) : StackOk m 16 := by
  unfold StackOk at *; rw [h2, hm]; exact h

theorem load_same {e m : Machine} (hm : m.mem = e.mem) (a : Word) (n : Nat) :
    m.load a n = e.load a n := by unfold Machine.load; rw [hm]

/-- The word a run reads at offset `off` of region `r` of an entry state, as the machine holds
it. -/
theorem word_cst {env : Env} {S : SState} {m : Machine} (hwf : Env.WF env S) (hm : Match env S m)
    {r off : Nat} {R : Region} (hR : S.regions[r]? = some R) (hb : off + 8 ≤ env.size r) :
    word m (env.base r + BitVec.ofNat 64 off) = (readConst S r off 8).eval env := by
  unfold word; rw [load_cst hwf hm hR hb]; rfl

/-- The callee-saved registers other than `sp`, and `ra`. -/
def keepS : List Nat := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem returns_S {e m' : Machine} {env : Env} {S : SState} (hm' : Match env S m')
    (hkeep : ∀ i ∈ keepS, S.reg i = .var i) (hv : ∀ i : Fin 32, i.val ∈ keepS → env.vars i = e.reg i)
    (h2 : m'.reg 2 = e.reg 2)
    (hpc : m'.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env) : Returns e m' := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hpc]; simp only [Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, notOne]
    rw [show env.vars 1 = e.reg 1 from hv 1 (by decide)]
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | hi
  · exact h2
  · have hk : i.val ∈ keepS := by
      simp only [keepS, List.mem_cons, List.mem_nil_iff, or_false]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (reg_var hm' i (hkeep i.val hk)).trans (hv i hk)

theorem ret_oblig_S {env : Env} {e : Machine} (hv : env.vars 1 = e.reg 1) (h : RetAligned e) :
    (Oblig.aligned (.bin .and (.var 1) (.lit 18446744073709551614)) 4).holds env := by
  simp only [Oblig.holds, Sym.eval_bin, Sym.eval_lit, Sym.eval_var, BinOp.eval, notOne, hv]; exact h

theorem inRange_add {b : Word} {n j : Nat} (hb : b.toNat + n < 2 ^ 64) (hj : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  unfold InRange; rw [toNat_add_ofNat (by omega)]; omega

/-- The entry cut's shape: region 0 is `ctx.chunks`. -/
def shapeE (m : Machine) : Shape := [((m.reg 10 + 16, 8), wordR)]

end ZesuExec.Fn.Scratch.RS
