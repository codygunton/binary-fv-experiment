import ZesuExec.Fn.BaDetect.Step
import ZesuExec.Vc.Tactics

/-!
# `detectAndRecord`: the frame region and the start state of a frame-only cut

`frame_ok`: the frame `[fb, fb + 0x820)` is a well-placed writable region, present at every
machine with `Core`. `cutF`: `CutOK`'s premises for a cut whose state is `SF` (the frame, `sp`
and `s0`), from `Core`.
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.HashMap
open ZesuExec.Fn.MergeInPlace (ovL)

theorem ovL_mem {l : List (Nat × Sym)} {i : Nat} {s : Sym} (h : ovL l i = some s) : (i, s) ∈ l := by
  unfold ovL at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have he := List.find?_some hp
  simp only [beq_iff_eq] at he
  subst he; exact hm

/-- `entry_match`'s register premise from the overrides' values. -/
theorem hov_of {env : Env} {m : Machine} {l : List (Nat × Sym)}
    (h : ∀ p ∈ l, p.2.eval env = m.reg (Fin.ofNat 32 p.1)) :
    ∀ i : Fin 32, i.val ≠ 0 → ∀ s, ovL l i.val = some s → s.eval env = m.reg i := by
  intro i _ s hs
  have := h _ (ovL_mem hs)
  simpa using this

theorem frame_regionOk {σ : Sig} (hpre : Pre σ) : RegionOk ((σ.fb, frameN), frameR) := by
  have h1 := (fp_ge hpre).1
  have h2 := (fp_ge hpre).2
  have h3 := fb_toNat hpre
  have hal : σ.fp.toNat % 16 = 0 := hpre.2.2.1.1
  refine ⟨fun s hs => by simp [frameR] at hs; exact hs, ?_, ?_⟩
  · simp only [frameR]; rw [h3]; simp only [frameN, stackN, hmStk, Layout.ramLo] at h1 ⊢; omega
  · simp only [frameR, if_true, writable, inRange, decide_eq_true_eq, Bool.and_eq_true]
    rw [h3]; simp only [frameN, stackN, hmStk, Layout.ramLo, Layout.ramHi] at h1 h2 ⊢; omega

theorem frame_present {σ : Sig} {m : Machine} (hc : Core σ m) :
    ∀ j < frameN, (m.mem (σ.fb + w j)).isSome := by
  intro j hj
  have hpre := hc.1
  apply hc.2.2.1.1
  have hs := hpre.2.2.1.2.2.2 (512 + j) (by simp [stackN, hmStk, frameN] at hj ⊢; omega)
  have : σ.fp - w stackN + w (512 + j) = σ.fb + w j := by
    have h1 := (fp_ge hpre).1
    simp only [Sig.fb, stackN, frameN, hmStk, Layout.ramLo] at h1 ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  simpa [this] using hs

theorem frm_eval {σ : Sig} {m : Machine} (hc : Core σ m) (regs : List (Word × Nat)) :
    (Sym.ptr 0 0).eval (entryEnv m (frm σ :: regs)) = m.reg 2 ∧
    (Sym.ptr 0 frameN).eval (entryEnv m (frm σ :: regs)) = m.reg 8 := by
  have hpre := hc.1
  refine ⟨?_, ?_⟩
  · simp [Sym.eval, Env.base, entryEnv, frm, hc.2.2.2.2.1]
  · simp only [Sym.eval, Env.base, entryEnv, frm, List.getD_cons_zero, hc.2.2.2.2.2.1]
    have h1 := (fp_ge hpre).1
    simp only [Sig.fb, frameN, stackN, hmStk, Layout.ramLo] at h1 ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega

/-- `CutOK`'s premises for a frame-only cut. -/
theorem cutF {σ : Sig} {m : Machine} (hc : Core σ m) :
    Env.WF (entryEnv m [frm σ]) SF ∧ Match (entryEnv m [frm σ]) SF m ∧
      RodataLoaded zesuImage m := by
  refine ⟨entry_wf [((σ.fb, frameN), frameR)] (by simpa using frame_regionOk hc.1) (by simp),
    entry_match ?_ ?_ (by simp), hc.2.1⟩
  · refine hov_of ?_
    have he := frm_eval (regs := []) hc
    simp only [fr, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨he.1, he.2⟩
  · intro r j hr hj
    simp at hr
    subst hr
    simp only [Env.size, Env.base, entryEnv, frm, List.getD_cons_zero] at hj ⊢
    exact frame_present hc j hj

end ZesuExec.Fn.BaDetect
