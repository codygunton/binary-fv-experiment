import ZesuExec.Fn.F6.Vc

/-! # F6 cut lemmas: every cut point's assertion matches its run's start state -/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## Cut lemmas -/

theorem F6.cut_0 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[0]! := by
  intro img
  show CutOK (F6.plan img) cE
  rintro g m ⟨h, hpc, hpre⟩
  subst h
  have e := Entry.of_pre g.rr g.sub hpre
  exact ⟨e.nums.wf g.m c0 ov [], entry_match e.nums e, e.ro, hpc⟩

theorem F6.cut_40 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[1]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, hs⟩ => ⟨e, hs.fr, hpc, xN_ok⟩

theorem AS_ok {k pc : Nat} {rR : Fin 32} {B : Nat} :
    CutOK (F6.plan img) (cutR pc xN (AS img k rR pc) B) :=
  cutR_ok fun _ _ ⟨e, hpc, _, _, hs⟩ => ⟨e, hs.d.fr, hpc, xN_ok⟩

theorem F6.cut_80 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[2]! := fun _ => AS_ok
theorem F6.cut_108 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[3]! := fun _ => AS_ok
theorem F6.cut_134 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[4]! := fun _ => AS_ok
theorem F6.cut_160 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[5]! := fun _ => AS_ok
theorem F6.cut_18c : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[6]! := fun _ => AS_ok
theorem F6.cut_1b8 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[7]! := fun _ => AS_ok
theorem F6.cut_1e4 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[8]! := fun _ => AS_ok
theorem F6.cut_210 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[9]! := fun _ => AS_ok
theorem F6.cut_23c : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[10]! := fun _ => AS_ok
theorem F6.cut_264 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[11]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, hs, _⟩ => ⟨e, hs.fr, hpc, xN_ok⟩
theorem F6.cut_300 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[12]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, hs, _⟩ => ⟨e, hs.fr, hpc, xN_ok⟩
theorem F6.cut_368 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[13]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, hs, _⟩ => ⟨e, hs.fr, hpc, xN_ok⟩

theorem AO_ok {k pc B : Nat} : CutOK (F6.plan img) (cutR pc xN (AO img k pc) B) :=
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, _, hs⟩ => ⟨e, hs.d.fr, hpc, xN_ok⟩

theorem F6.cut_400 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[14]! := fun _ => AO_ok
theorem F6.cut_438 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[15]! := fun _ => AO_ok
theorem F6.cut_464 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[16]! := fun _ => AO_ok
theorem F6.cut_4a8 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[17]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, _, hs, r23, _⟩ => ⟨e, hs.fr, hpc, x15_ok r23⟩
theorem F6.cut_4e4 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[18]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, _, _, hs, _, _, r23, r24, _⟩ =>
    ⟨e, hs.fr, hpc, x16_ok r23 r24⟩
theorem F6.cut_568 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[19]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, _, _, hs, r23, r24, _⟩ => ⟨e, hs.fr, hpc, x16_ok r23 r24⟩
theorem F6.cut_59c : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[20]! := fun _ =>
  cutR_ok fun _ _ ⟨e, hpc, _, _, _, _, _, _, _, hs, r23, r24, r18, _⟩ =>
    ⟨e, hs.fr, hpc, x18_ok r23 r24 r18⟩
theorem F6.cut_2d0 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[21]! := fun _ =>
  cutL_ok fun _ _ ⟨e, _, _, _, _, _, _, hI, _⟩ => ⟨e, hI.frm (by decide), hI.pc, _, hI.cur⟩
theorem F6.cut_334 : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[22]! := fun _ =>
  cutL_ok fun _ _ ⟨e, _, _, _, _, _, _, _, hI, _⟩ => ⟨e, hI.frm (by decide), hI.pc, _, hI.cur⟩
theorem F6.cut_39c : ∀ img : Image, CutOK (F6.plan img) (F6.plan img).cuts[23]! := fun _ =>
  cutL_ok fun _ _ ⟨e, _, _, _, _, _, _, _, _, hI, _⟩ => ⟨e, hI.frm (by decide), hI.pc, _, hI.cur⟩

end ZesuExec.Fn.F6
