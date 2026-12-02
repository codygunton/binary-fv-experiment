import ZesuExec.Fn.Rotate.C8330.Runs
import ZesuExec.Fn.Rotate.Attr
import ZesuExec.Vc.Form
import ZesuExec.Vc.SimpAttr
import ZesuExec.Vc.Facts

/-!
# `mem.rotate__anon_8330`: the cut assertions in the assertion form (programme plan S24, S25)

The assertions of `Rotate.OuterA`, `InnerA` and `EpiA` written as `Vc.Form`s (`σ` = the entry
machine `m`, current machine `mh`): the copy's register equations and the inner loops' byte
pointers (a), `Common` and the slice `SliceIs … (revAt …)` (b), the loop bounds (c), `Pre` (d).
The logical variables are the swap `i` (`x 0`) and, at inner loop heads, the byte `k` (`x 1`).
`outer_iff`, `inner_iff`, `epi_iff`, `fE_iff`: each form means the assertion it replaces.

The slice fact has an evaluator (`SliceIs` is decidable), so `zesu-assert-test` checks it on
the snapshots of `map/snaps/mem.rotate__anon_8330`; `Pre` and `Common` have none (they quantify
over all of memory). `fI1_bad` is a deliberately wrong invariant for the screen: swap `i` with
`k+1` bytes done where the loop has done `k`.
-/

namespace ZesuExec.Fn.Rotate.C8330
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.Rotate

instance (E n : Nat) (p : Word) (m : Machine) (G : Nat → Nat → Byte) :
    Decidable (SliceIs E n p m G) := by unfold SliceIs; infer_instance

/-! ## For `leaf_check`: a fact `Pre` gives, the inner loops' region bases (the step lemmas of
`Rotate/Cuts` are tagged there) -/

@[zesu_fact] theorem pre_amt {c : Cfg} {img : Image} {m : Machine} (h : PreAt c img m) :
    amt m ≤ len m := h.2.2.2.1

@[zesu_simp] theorem envI_base0 (lo hi : Nat) (mh : Machine) :
    (envI lo hi mh).base 0 = mh.reg (Fin.ofNat 32 lo) := rfl
@[zesu_simp] theorem envI_base1 (lo hi : Nat) (mh : Machine) :
    (envI lo hi mh).base 1 = mh.reg (Fin.ofNat 32 hi) := rfl

/-! ## Register equations (`p` = `a0`, `n` = `a1`, `a` = `a2` at entry) -/

/-- The word `-48`. -/
@[zesu_simp] def mE : Word := w (2 ^ 64 - 48)

@[rot_simp, zesu_simp] def eqO1 (m : Machine) (i : Nat) : List (Nat × Word) :=
  [(10, ptr m), (11, w (len m)), (12, w (amt m)), (15, w (amt m / 2)), (16, w i),
   (13, w (16 * amt m)), (14, w (64 * amt m)), (17, w (48 * amt m)),
   (5, ptr m + w (48 * (amt m - 1 - i))), (6, mE), (7, ptr m + w (48 * i))]
@[rot_simp, zesu_simp] def eqI1 (m : Machine) (i _k : Nat) : List (Nat × Word) :=
  eqO1 m i ++ [(28, ptr m + w (48 * (amt m - i)))]

@[rot_simp, zesu_simp] def eqO2 (m : Machine) (i : Nat) : List (Nat × Word) :=
  [(10, ptr m), (11, w (len m)), (17, w i), (16, w ((len m - amt m) / 2)), (12, w (16 * len m)),
   (15, w (64 * len m)), (13, w (48 * len m)), (14, ptr m + w (48 * (amt m + i))),
   (5, ptr m + w (48 * (len m - 1 - i))), (6, mE)]
@[rot_simp, zesu_simp] def eqI2 (m : Machine) (i _k : Nat) : List (Nat × Word) :=
  eqO2 m i ++ [(7, ptr m + w (48 * (len m - i)))]

@[rot_simp, zesu_simp] def eqO3 (m : Machine) (i : Nat) : List (Nat × Word) :=
  [(10, ptr m), (13, w i), (11, w (len m / 2)), (15, w (48 * len m)),
   (12, ptr m + w (48 * (len m - 1 - i))), (14, mE), (16, ptr m + w (48 * i))]
@[rot_simp, zesu_simp] def eqI3 (m : Machine) (i _k : Nat) : List (Nat × Word) :=
  eqO3 m i ++ [(17, ptr m + w (48 * (len m - i)))]

/-! ## The forms -/

def preF : Fact Machine := ⟨.atom, "Pre", fun m _ _ => PreAt cfg image m, none⟩
def commonF : Fact Machine := ⟨.mem, "Common", fun m _ mh => Common cfg image m mh, none⟩

/-- The entry: the machine is the entry machine. -/
def fE : Form Machine where
  pc := entry
  facts := [⟨.mem, "entry", fun m _ mh => mh = m, none⟩, preF]

/-- An outer loop head of reversal `φ` before swap `x 0`. -/
def outerF (φ : Ph) (pc : Nat) (eqs : Machine → Nat → List (Nat × Word)) : Form Machine where
  pc := pc
  nv := 1
  regs := fun m x => eqs m (x 0)
  facts := [preF, commonF,
    Fact.dec .lin "2i+2 ≤ L" fun m x _ => 2 * x 0 + 2 ≤ φ.L m,
    Fact.dec .mem "slice" fun m x mh =>
      SliceIs cfg.E (len m) (ptr m) mh (revAt (φ.lo m) (φ.L m) (x 0) 0 (φ.G cfg m))]

/-- An inner loop head of reversal `φ` before byte `x 1` of swap `x 0`. -/
def innerF (φ : Ph) (pc lo hi : Nat) (eqs : Machine → Nat → Nat → List (Nat × Word)) :
    Form Machine where
  pc := pc
  nv := 2
  regs := fun m x =>
    (lo, ptr m + w (cfg.E * (φ.lo m + x 0) + x 1)) ::
    (hi, ptr m + w (cfg.E * (φ.lo m + (φ.L m - 1 - x 0)) + x 1)) :: eqs m (x 0) (x 1)
  facts := [preF, commonF,
    Fact.dec .lin "2i+2 ≤ L" fun m x _ => 2 * x 0 + 2 ≤ φ.L m,
    Fact.dec .lin "k < E" fun _ x _ => x 1 < cfg.E,
    Fact.dec .mem "slice" fun m x mh =>
      SliceIs cfg.E (len m) (ptr m) mh (revAt (φ.lo m) (φ.L m) (x 0) (x 1) (φ.G cfg m))]

/-- The epilogue: the three reversals done. -/
def epiF (pc : Nat) : Form Machine where
  pc := pc
  facts := [preF, commonF,
    Fact.dec .mem "slice" fun m _ mh => SliceIs cfg.E (len m) (ptr m) mh (G3 cfg m)]

def fO1 : Form Machine := outerF .one o1 eqO1
def fI1 : Form Machine := innerF .one i1 29 30 eqI1
def fO2 : Form Machine := outerF .two o2 eqO2
def fI2 : Form Machine := innerF .two i2 28 29 eqI2
def fO3 : Form Machine := outerF .three o3 eqO3
def fI3 : Form Machine := innerF .three i3 5 6 eqI3
def fEp : Form Machine := epiF epi

/-- For the screen only (no cut uses it): `fI1` claiming one byte more of swap `i` done. -/
def fI1_bad : Form Machine :=
  { fI1 with
    facts := [preF, commonF,
      Fact.dec .mem "slice (k+1 bytes)" fun m x mh =>
        SliceIs cfg.E (len m) (ptr m) mh (revAt 0 (amt m) (x 0) (x 1 + 1) (G0 cfg m))] }

/-! ## The forms mean the assertions they replace -/

theorem regsAre_iff {mh : Machine} : ∀ {l : List (Nat × Word)}, RegsAre mh l ↔ Regs mh l
  | [] => Iff.rfl
  | (_, _) :: _ => and_congr Iff.rfl regsAre_iff

variable {m mh : Machine}

theorem fE_iff : fE.A m mh ↔ (mh = m ∧ mh.pc.toNat = entry ∧ PreAt cfg image m) :=
  ⟨fun ⟨hpc, _, _, he, hp, _⟩ => ⟨he, hpc, hp⟩, fun ⟨he, hpc, hp⟩ => ⟨hpc, trivial, trivial, he, hp, trivial⟩⟩

theorem outer_iff {φ : Ph} {pc : Nat} {eqs : Machine → Nat → List (Nat × Word)} :
    (outerF φ pc eqs).A m mh ↔ OuterA cfg image φ pc eqs m mh :=
  ⟨fun ⟨hpc, i, hr, _, hp, hc, hi, hs, _⟩ => ⟨hp, hpc, hc, i, hi, hs, regsAre_iff.mpr hr⟩,
   fun ⟨hp, hpc, hc, i, hi, hs, hr⟩ => ⟨hpc, i, regsAre_iff.mp hr, trivial, hp, hc, hi, hs, trivial⟩⟩

theorem inner_iff {φ : Ph} {pc lo hi : Nat} {eqs : Machine → Nat → Nat → List (Nat × Word)} :
    (innerF φ pc lo hi eqs).A m mh ↔ InnerA cfg image φ pc lo hi eqs m mh :=
  ⟨fun ⟨hpc, i, k, ⟨hlo, hhi, hr⟩, _, hp, hc, hi, hk, hs, _⟩ =>
    ⟨hp, hpc, hc, i, k, hi, hk, hs, hlo, hhi, regsAre_iff.mpr hr⟩,
   fun ⟨hp, hpc, hc, i, k, hi, hk, hs, hlo, hhi, hr⟩ =>
    ⟨hpc, i, k, ⟨hlo, hhi, regsAre_iff.mp hr⟩, trivial, hp, hc, hi, hk, hs, trivial⟩⟩

theorem epi_iff {pc : Nat} : (epiF pc).A m mh ↔ EpiA cfg image pc m mh :=
  ⟨fun ⟨hpc, _, _, hp, hc, hs, _⟩ => ⟨hp, hpc, hc, hs⟩,
   fun ⟨hp, hpc, hc, hs⟩ => ⟨hpc, trivial, trivial, hp, hc, hs, trivial⟩⟩

end ZesuExec.Fn.Rotate.C8330
