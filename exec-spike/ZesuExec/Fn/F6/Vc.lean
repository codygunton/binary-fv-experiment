import ZesuExec.Fn.F6.Steps
import ZesuExec.Fn.F6.Runs

/-!
# F6 in the obligation framework (programme plan S4, legacy conversion)

Plan `F6`: the map's 24 cut points — the entry, the 20 call-return points and the three loop
heads — with the runs of `Fn/F6/Runs.lean`. The assertion at a return point is the machine state
the spike's per-cut theorem took (`DSt`/`NSt`/`SSt`/`OSt` plus registers, frame words and the walk
position), with the entry facts `Entry img m`; its budget is the spike's constant. At a loop head
the assertion is `LInv` plus what the loop's exit needs, with budget `((a2 - a1) - 1) * 5 + E` read
off the machine. The callees: decodeItem (`kD`) and nextUint64 (`kN`) by return address; the
error paths tail-call `memcpy` (`tail`). `zesu_assemble F6` (in `Fn/F6/Proof.lean`) gives
`F6.reach`, from which `Fn/F6/Proof.lean` derives `f6_spec_of`.

The plan is over any image `img` (programme plan S38.5, RECIPE "Functions with callees"), its runs
over `F6.image`: `σ = Sig img` carries the entry machine, decodeItem's and nextUint64's contracts
over `img` (`c2`, `c3`), which the callees `kD`, `kN` use, and the two facts about `img` that
`Entry` holds. The cut lemmas are in `Cuts.lean`, the leaves in `Leaves*.lean`.
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

variable {img : Image}

/-! ## The outer list (`F6+0x40`) -/

theorem sl_all (m : Machine) : sl m 0 (m.reg 12).toNat = inputOf m := by
  rw [sl, List.drop_zero, List.take_of_length_le (Nat.le_of_eq (inputOf_length m))]
/-! ## The entry -/

/-- The prologue's leaf: frame registers set, only the frame written. -/
def entryOK (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 0 && lS.reg 8 == .ptr 0 400 && lS.reg 9 == .ptr 1 0 &&
    calleeVars.all (fun i => lS.reg i == .var i) && lS.mem.all (fun w => w.r == 0) &&
    lS.regions == regionsR

/-- The frame invariant after the prologue. -/
theorem entry_fr {m m1 : Machine} (n : Nums m) (e : Entry img m) {lS : SState}
    (hm1 : Match (envC m m c0) lS m1) (hfr : SameOutside (InWritable (envC m m c0) S0) m m1)
    (hk : entryOK lS = true)
    (hsv : ∀ k < 10, ∀ t < 8,
      F2.wview lS.mem 0 (392 - 8 * k + t) = some (.var (savedRegs.getD k 0), t)) :
    Fr m m1 := by
  have ef := envC_facts m m c0
  have hk' := hk
  simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at hk'
  obtain ⟨⟨⟨⟨⟨k2, k8⟩, k9⟩, kv⟩, kw⟩, hreg⟩ := hk'
  have g := reg_eval hm1
  have hfm : ∀ j < 400, m1.mem (frB m + BitVec.ofNat 64 j) =
      some (memByte (envC m m c0) lS.mem 0 j) := fun j hj => by
    have := hm1.mem 0 j (by rw [hreg]; decide) (by rw [ef.s0]; exact hj)
    rwa [ef.b0] at this
  refine ⟨?_, ?_, ?_, fun i hi => ?_, fun k hk10 t ht => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [g 2]; show (lS.reg 2).eval _ = _; rw [k2]; simp [Sym.eval, ef.b0]
  · rw [g 8]; show (lS.reg 8).eval _ = _; rw [k8]; simp [Sym.eval, ef.b0, frB, BitVec.sub_add_cancel]
  · rw [g 9]; show (lS.reg 9).eval _ = _; rw [k9]; simp [Sym.eval, ef.b1]
  · rw [g i, eq_of_beq (List.all_eq_true.mp kv i.val hi)]; exact ef.v i
  · rw [hfm _ (by omega), mb_some (hsv k hk10 t ht)]
    have hlt : savedRegs.getD k 0 < 32 := by revert k; decide
    have hfin : (Fin.ofNat 32 (savedRegs.getD k 0) : Fin 32) = ⟨savedRegs.getD k 0, hlt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [Sym.eval_var, show savedRegs.getD k 0 = (⟨savedRegs.getD k 0, hlt⟩ : Fin 32).val from rfl,
      ef.v, savedVal, hfin]
  · by_cases hj' : 112 ≤ j
    · have he : m.reg 2 - 512 + BitVec.ofNat 64 j = frB m + BitVec.ofNat 64 (j - 112) := by
        rw [n.fr_stack (by omega), show 112 + (j - 112) = j by omega]
      rw [he, hfm _ (by omega)]; rfl
    · have hhi := n.spHi; unfold Layout.ramHi at hhi
      have hlo := n.spLo; unfold Layout.ramLo at hlo
      have hj2 : (m.reg 2 - 512 + BitVec.ofNat 64 j).toNat = (m.reg 2).toNat - 512 + j := by
        rw [toNat_add_ofNat (by rw [n.sp512]; omega), n.sp512]
      have hf := n.fr
      have hd1 := n.d1
      rw [hfr _ fun hw => by
        rcases n.writable hw with h | h <;> simp only [InRange, hf, hj2] at h <;> omega]
      exact e.stack.2.2.2 j hj
  · by_cases hw : InWritable (envC m m c0) S0 a
    · rcases n.writable hw with h | h
      · exfalso; apply ha
        unfold InRange at h ⊢
        have h1 := n.fr; have h2 := n.sp512; have h3 := n.spLo; unfold Layout.ramLo at h3
        omega
      · obtain ⟨r, R, j, hR, hwr, hj, rfl⟩ := hw
        have hr := (List.getElem?_eq_some_iff.mp hR).1
        simp only [S0, entryState, regionsR, List.length_cons, List.length_nil] at hr
        have hr1 : r = 1 := by
          rcases Nat.lt_or_ge r 1 with h0 | h0
          · exfalso; apply ha
            have : r = 0 := by omega
            subst this
            rw [ef.b0] at h ⊢; rw [ef.s0] at hj
            unfold InRange at h ⊢
            have h1 := n.fr; have h2 := n.sp512; have h3 := n.spLo; have h4 := n.frj (j := j) (by omega)
            unfold Layout.ramLo at h3
            omega
          · rcases Nat.lt_or_ge r 2 with h1 | h1
            · omega
            · exfalso
              have : r = 2 := by omega
              subst this
              have := (List.getElem?_eq_some_iff.mp hR).2
              simp [S0, entryState, regionsR] at this
              subst this; simp [inputR] at hwr
        subst hr1
        rw [hm1.mem 1 j (by rw [hreg]; decide) hj, memByte_nowrite (fun w hw => by
          have := List.all_eq_true.mp kw w hw; simp only [beq_iff_eq] at this
          simp [Write.covers, this]), ef.by0]
        have := e.resP j (by rw [ef.s1] at hj; exact hj)
        rw [← ef.b1] at this
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
        rw [hb]; rfl
    · exact hfr a hw

theorem entry_match {m : Machine} (n : Nums m) (e : Entry img m) : Match (envC m m c0) S0 m := by
  have ef := envC_facts m m c0
  refine F2.entry_match_vars (by decide) (fun i hi s hs => ?_) (fun r j hr hj => ?_) (fun w hw => ?_)
  · simp only [ov] at hs
    by_cases e2 : i.val = 2
    · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
      rw [show i = 2 from Fin.ext e2]
      show (Sym.ptr 0 400).eval (envC m m c0) = _
      simp [Sym.eval, ef.b0, frB, BitVec.sub_add_cancel]
    by_cases e10 : i.val = 10
    · simp [e10] at hs; subst hs
      rw [show i = 10 from Fin.ext e10]
      show (Sym.ptr 1 0).eval (envC m m c0) = _
      simp [Sym.eval, ef.b1]
    by_cases e11 : i.val = 11
    · simp [e11] at hs; subst hs
      rw [show i = 11 from Fin.ext e11]
      show (Sym.ptr 2 0).eval (envC m m c0) = _
      simp [Sym.eval, ef.b2]
    simp [e2, e10, e11] at hs
  · show (m.mem ((envC m m c0).base r + BitVec.ofNat 64 j)).isSome
    simp only [regionsR, List.length_cons, List.length_nil] at hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    change j < (envC m m c0).size r at hj
    rcases hr3 with rfl | rfl | rfl
    · rw [ef.b0]; rw [ef.s0] at hj
      rw [n.fr_stack hj]; exact e.stack.2.2.2 _ (by omega)
    · rw [ef.b1]; rw [ef.s1] at hj; exact e.resP j hj
    · rw [ef.b2]; rw [ef.s2] at hj; exact e.inP j hj
  · simp at hw

/-! ## Assertions

`m` is the entry machine (`σ`'s `m`), `mh` the machine at the cut. Each assertion is the entry
facts, the pc, and the hypotheses of the spike's theorem for that cut. -/

def A0 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret0 ∧ DSt m mh 8 0 (m.reg 12).toNat

/-- After decodeItem for required skip field `k`. -/
def AS (img : Image) (k : Nat) (rR : Fin 32) (pc : Nat) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = pc ∧ ∃ o r, SSt m mh k rR o r

def A9 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret9 ∧ ∃ o r, DSt m mh 280 o r ∧
    mh.reg 18 = m.reg 11 + BitVec.ofNat 64 o ∧ mh.reg 19 = BitVec.ofNat 64 r ∧
    walk (inputOf m) = fieldWalk (schedule.drop 9) (sl m o r) []

def A10 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret10 ∧ ∃ o r v0, DSt m mh 280 o r ∧
    mh.reg 18 = m.reg 11 + BitVec.ofNat 64 o ∧ mh.reg 20 = BitVec.ofNat 64 r ∧
    mh.reg 21 = BitVec.ofNat 64 v0 ∧ walk (inputOf m) = fieldWalk (schedule.drop 10) (sl m o r) [v0]

def A11 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret11 ∧ ∃ o r v0 v1, DSt m mh 280 o r ∧
    mh.reg 19 = m.reg 11 + BitVec.ofNat 64 o ∧ mh.reg 18 = BitVec.ofNat 64 r ∧
    mh.reg 21 = BitVec.ofNat 64 v0 ∧ mh.reg 22 = BitVec.ofNat 64 v1 ∧
    walk (inputOf m) = fieldWalk (schedule.drop 11) (sl m o r) [v0, v1]

/-- After decodeItem for optional skip field `k` (12..14). -/
def AO (img : Image) (k pc : Nat) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = pc ∧ ∃ o r v0 v1 v2, OSt m mh k o r v0 v1 v2

def A15 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret15 ∧ ∃ o r v0 v1 v2, NSt m mh 144 o r ∧
    mh.reg 23 = BitVec.ofNat 64 noneConst ∧ mh.reg 21 = BitVec.ofNat 64 v0 ∧
    mh.reg 22 = BitVec.ofNat 64 v1 ∧ mh.reg 20 = BitVec.ofNat 64 v2 ∧ 0 < r ∧
    walk (inputOf m) = fieldWalk [.optInt, .optSkip, .optInt, .optInt] (sl m o r) [v0, v1, v2]

def A16 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret16 ∧ ∃ o r v0 v1 v2 v3, DSt m mh 176 o r ∧
    mh.reg 19 = m.reg 11 + BitVec.ofNat 64 o ∧ mh.reg 18 = BitVec.ofNat 64 r ∧
    mh.reg 23 = BitVec.ofNat 64 noneConst ∧ mh.reg 24 = frB m + BitVec.ofNat 64 160 ∧
    mh.reg 21 = BitVec.ofNat 64 v0 ∧ mh.reg 22 = BitVec.ofNat 64 v1 ∧
    mh.reg 20 = BitVec.ofNat 64 v2 ∧ FW m mh 160 v3 ∧ mh.mem (frB m + BitVec.ofNat 64 168) = some 1 ∧
    0 < r ∧ walk (inputOf m) = fieldWalk [.optSkip, .optInt, .optInt] (sl m o r) [v0, v1, v2, v3]

def A17 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret17 ∧ ∃ o r v0 v1 v2 v3, NSt m mh 216 o r ∧
    mh.reg 23 = BitVec.ofNat 64 noneConst ∧ mh.reg 24 = frB m + BitVec.ofNat 64 160 ∧
    mh.reg 21 = BitVec.ofNat 64 v0 ∧ mh.reg 22 = BitVec.ofNat 64 v1 ∧
    mh.reg 20 = BitVec.ofNat 64 v2 ∧ FW m mh 160 v3 ∧ mh.mem (frB m + BitVec.ofNat 64 168) = some 1 ∧
    0 < r ∧ walk (inputOf m) = fieldWalk [.optInt, .optInt] (sl m o r) [v0, v1, v2, v3]

def A18 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ mh.pc.toNat = ret18 ∧ ∃ o r v0 v1 v2 v3 v4, NSt m mh 248 o r ∧
    mh.reg 23 = BitVec.ofNat 64 noneConst ∧ mh.reg 24 = frB m + BitVec.ofNat 64 160 ∧
    mh.reg 18 = frB m + BitVec.ofNat 64 232 ∧
    mh.reg 21 = BitVec.ofNat 64 v0 ∧ mh.reg 22 = BitVec.ofNat 64 v1 ∧
    mh.reg 20 = BitVec.ofNat 64 v2 ∧ FW m mh 160 v3 ∧ mh.mem (frB m + BitVec.ofNat 64 168) = some 1 ∧
    FW m mh 232 v4 ∧ mh.mem (frB m + BitVec.ofNat 64 240) = some 1 ∧
    0 < r ∧ walk (inputOf m) = fieldWalk [.optInt] (sl m o r) [v0, v1, v2, v3, v4]

/-- Loop head of field 9: `LInv` from the loop entry `mh0`, and what the exit needs. -/
def AL9 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ ∃ mh0 o r h p j, LInv m mh0 mh 21 loop9 o h p j ∧ o + r ≤ (m.reg 12).toNat ∧
    h + p ≤ r ∧ mh0.reg 18 = m.reg 11 + BitVec.ofNat 64 o ∧ mh0.reg 19 = BitVec.ofNat 64 r ∧
    mh0.reg 10 = BitVec.ofNat 64 (h + p) ∧
    walk (inputOf m) = fieldWalk (schedule.drop 10) (sl m (o + (h + p)) (r - (h + p)))
      [F2.bigEndian (sl m (o + h) p)]

def AL10 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ ∃ mh0 o r h p j v0, LInv m mh0 mh 22 loop10 o h p j ∧ o + r ≤ (m.reg 12).toNat ∧
    h + p ≤ r ∧ mh0.reg 18 = m.reg 11 + BitVec.ofNat 64 o ∧ mh0.reg 20 = BitVec.ofNat 64 r ∧
    mh0.reg 10 = BitVec.ofNat 64 (h + p) ∧ mh0.reg 21 = BitVec.ofNat 64 v0 ∧
    walk (inputOf m) = fieldWalk (schedule.drop 11) (sl m (o + (h + p)) (r - (h + p)))
      [v0, F2.bigEndian (sl m (o + h) p)]

def AL11 (img : Image) (m mh : Machine) : Prop :=
  Entry img m ∧ ∃ mh0 o r h p j v0 v1, LInv m mh0 mh 20 loop11 o h p j ∧
    o + r ≤ (m.reg 12).toNat ∧ h + p ≤ r ∧ mh0.reg 18 = BitVec.ofNat 64 r ∧
    mh0.reg 19 = m.reg 11 + BitVec.ofNat 64 o ∧ mh0.reg 10 = BitVec.ofNat 64 (h + p) ∧
    mh0.reg 21 = BitVec.ofNat 64 v0 ∧ mh0.reg 22 = BitVec.ofNat 64 v1 ∧
    walk (inputOf m) = fieldWalk (schedule.drop 12) (sl m (o + (h + p)) (r - (h + p)))
      [v0, v1, F2.bigEndian (sl m (o + h) p)]

/-! ## The ghost, cut points, callees, the plan -/

/-- The plan's ghost over the image `img`: the entry machine, decodeItem's and nextUint64's
contracts over `img`, and the facts about `img` that `Entry` holds. -/
structure Sig (img : Image) where
  m : Machine
  c2 : F2.Contract img
  c3 : F3.Contract img
  rr : img.RoRange
  sub : image.Sub img

/-- A return cut point: `Env` with `var 32 = 0`, constant budget. -/
def cutR (pc : Nat) (x : Nat → Option Sym) (A : Machine → Machine → Prop) (B : Nat) :
    Cut (Sig img) :=
  ⟨pc, SC x, fun g mh => A g.m mh, fun g mh => envC g.m mh c0, fun _ _ => B⟩

/-- The loop budget: `a2 - a1` payload bytes left, 5 instructions each but the last. -/
def budL (E : Nat) (mh : Machine) : Nat := ((mh.reg 12 - mh.reg 11).toNat - 1) * 5 + E

/-- A loop head: `var 32` is the cursor's input offset `a1 - a1₀`. -/
def cutL (pc : Nat) (A : Machine → Machine → Prop) (E : Nat) : Cut (Sig img) :=
  ⟨pc, SC xL, fun g mh => A g.m mh, fun g mh => envC g.m mh (mh.reg 11 - g.m.reg 11),
    fun _ mh => budL E mh⟩

/-- The entry: `σ`'s machine is the entry machine itself. -/
def cE : Cut (Sig img) :=
  ⟨entry, S0, fun g mh => mh = g.m ∧ mh.pc.toNat = entry ∧ PreAt img g.m,
    fun g mh => envC g.m mh c0, fun _ _ => 2178⟩

def cR0 : Cut (Sig img) := cutR ret0 xN (A0 img) 2087
def cS0 : Cut (Sig img) := cutR addr% F6 + 0x80 xN (AS img 0 18 addr% F6 + 0x80) 1999
def cS1 : Cut (Sig img) := cutR addr% F6 + 0x108 xN (AS img 1 18 addr% F6 + 0x108) 1913
def cS2 : Cut (Sig img) := cutR addr% F6 + 0x134 xN (AS img 2 18 addr% F6 + 0x134) 1827
def cS3 : Cut (Sig img) := cutR addr% F6 + 0x160 xN (AS img 3 18 addr% F6 + 0x160) 1741
def cS4 : Cut (Sig img) := cutR addr% F6 + 0x18c xN (AS img 4 18 addr% F6 + 0x18c) 1655
def cS5 : Cut (Sig img) := cutR addr% F6 + 0x1b8 xN (AS img 5 18 addr% F6 + 0x1b8) 1569
def cS6 : Cut (Sig img) := cutR addr% F6 + 0x1e4 xN (AS img 6 18 addr% F6 + 0x1e4) 1483
def cS7 : Cut (Sig img) := cutR addr% F6 + 0x210 xN (AS img 7 18 addr% F6 + 0x210) 1397
def cS8 : Cut (Sig img) := cutR addr% F6 + 0x23c xN (AS img 8 20 addr% F6 + 0x23c) 1311
def c9 : Cut (Sig img) := cutR ret9 xN (A9 img) 1226
def c10 : Cut (Sig img) := cutR ret10 xN (A10 img) 1091
def c11 : Cut (Sig img) := cutR ret11 xN (A11 img) 955
def c12 : Cut (Sig img) := cutR ret12 xN (AO img 12 ret12) 818
def c13 : Cut (Sig img) := cutR ret13 xN (AO img 13 ret13) 732
def c14 : Cut (Sig img) := cutR ret14 xN (AO img 14 ret14) 646
def c15 : Cut (Sig img) := cutR ret15 x15 (A15 img) 472
def c16 : Cut (Sig img) := cutR ret16 x16 (A16 img) 382
def c17 : Cut (Sig img) := cutR ret17 x16 (A17 img) 210
def c18 : Cut (Sig img) := cutR ret18 x18 (A18 img) 37
/-- Loop exits: 12, 13, 14 instructions, decodeItem (75), the next field's budget. -/
def cL9 : Cut (Sig img) := cutL loop9 (AL9 img) 1178
def cL10 : Cut (Sig img) := cutL loop10 (AL10 img) 1043
def cL11 : Cut (Sig img) := cutL loop11 (AL11 img) 907

/-- decodeItem (F2) by its contract over `img` (the ghost's `c2`), with `Preserved`. -/
def kD : Callee (Sig img) img where
  entry := F2.entry
  bound := F2.bound
  Pre := fun _ _ => F2.PreAt img
  Post := fun _ _ m m' => F2.Post m m' ∧ Preserved m m'
  spec := fun g _ m hpc hpre => Reaches.preserve (g.c2 m hpc hpre)

/-- nextUint64 (F3) by its contract over `img` (the ghost's `c3`), with `Preserved`. -/
def kN : Callee (Sig img) img where
  entry := F3.entry
  bound := F3.bound
  Pre := fun _ _ => F3.PreAt img
  Post := fun _ _ m m' => F3.Post m m' ∧ Preserved m m'
  spec := fun g _ m hpc hpre => Reaches.preserve (g.c3 m hpc hpre)

def vcPlan (img : Image) : Plan (Sig img) img where
  cuts := [cE, cR0, cS0, cS1, cS2, cS3, cS4, cS5, cS6, cS7, cS8, c9, c10, c11, c12, c13, c14,
    c15, c16, c17, c18, cL9, cL10, cL11]
  fuel := 400
  leaves := fun pc =>
    if pc = entry then runE_leaves else if pc = ret0 then run0_leaves
    else if pc = addr% F6 + 0x80 then runS0_leaves else if pc = addr% F6 + 0x108 then runS1_leaves
    else if pc = addr% F6 + 0x134 then runS2_leaves else if pc = addr% F6 + 0x160 then runS3_leaves
    else if pc = addr% F6 + 0x18c then runS4_leaves else if pc = addr% F6 + 0x1b8 then runS5_leaves
    else if pc = addr% F6 + 0x1e4 then runS6_leaves else if pc = addr% F6 + 0x210 then runS7_leaves
    else if pc = addr% F6 + 0x23c then runS8_leaves else if pc = ret9 then run9_leaves
    else if pc = ret10 then run10_leaves else if pc = ret11 then run11_leaves
    else if pc = ret12 then run12_leaves else if pc = ret13 then run13_leaves
    else if pc = ret14 then run14_leaves else if pc = ret15 then run15_leaves
    else if pc = ret16 then run16_leaves else if pc = ret17 then run17_leaves
    else if pc = ret18 then run18_leaves else if pc = loop9 then runL9_leaves
    else if pc = loop10 then runL10_leaves else if pc = loop11 then runL11_leaves else []
  callee := fun r => if r = ret15 ∨ r = ret17 ∨ r = ret18 then some kN else some kD
  Post := fun g => Post g.m
  tail := fun pc => if pc = Layout.memcpyEntry then some (Callee.memcpy (Sig img) img) else none

/-- The return alignment at a return of any cut: the saved `ra` (`var 33`) is the entry's. -/
@[zesu_oblig] theorem ra_oblig {m mh : Machine} {c : Word} (e : Entry img m) :
    (Oblig.aligned (.bin .and (.var 33) (.lit 18446744073709551614)) 4).holds (envC m mh c) := by
  have := e.ra; unfold RetAligned at this
  simpa [Oblig.holds, Sym.eval, BinOp.eval, F2.notOne, envC, Env.setVars, savedVal, savedRegs]
    using this

zesu_plan F6 (img) over image := vcPlan img

/-! ## Leaf and cut goals: generic steps -/

/-- A leaf goal from a cut whose run starts at step 0. -/
theorem lg {c : Cut (Sig img)} {l : Leaf} (hS : c.S.steps = 0)
    (h : ∀ g mh, c.A g mh → (∀ b ∈ l.conds, b.eval (c.env g mh) = true) →
      (∀ o ∈ l.obligs, o.holds (c.env g mh)) ∧ l.S.steps ≤ c.budget g mh ∧
      ∀ m', Match (c.env g mh) l.S m' → ExitOk (c.env g mh) l.exit m' →
        SameOutside (InWritable (c.env g mh) c.S) mh m' →
        ExitGoal (F6.plan img) g m' (c.budget g mh - l.S.steps) l.exit) :
    LeafGoal (F6.plan img) c l := by
  intro g mh hA hc
  rw [hS, Nat.sub_zero]
  exact h g mh hA hc

/-- A return: the postcondition. -/
theorem ret_goal {g : Sig img} {m' : Machine} {rem : Nat} {t : Sym} (h : Post g.m m') :
    ExitGoal (F6.plan img) g m' rem (.ret t) := h

/-- The `memcpy` tail call. -/
theorem mc_goal {g : Sig img} {mf : Machine} {rem : Nat}
    (h : MemcpyPre mf ∧ ∀ m2, MemcpyPost mf m2 → Post g.m m2)
    (hpc : mf.pc.toNat = Layout.memcpyEntry) (hrem : 3 ≤ rem) :
    ExitGoal (F6.plan img) g mf rem (.at Layout.memcpyEntry) :=
  ExitGoal.at_tail (k := Callee.memcpy (Sig img) img) rfl ⟨(), hpc, h.1, hrem, h.2⟩

/-- A call: the callee's precondition, and the assertion at the return cut after it. -/
theorem call_goal {g : Sig img} {m1 : Machine} {rem t r : Nat} {k : Callee (Sig img) img}
    {x : k.X} (hk : (F6.plan img).callee r = some k) (hpc : m1.pc.toNat = k.entry)
    {c' : Cut (Sig img)} (hc' : c' ∈ (F6.plan img).cuts) (hcpc : c'.pc = r)
    (hb : ∀ m2, k.bound + c'.budget g m2 ≤ rem)
    (h : k.Pre g x m1 ∧ ∀ m2, k.Post g x m1 m2 → m2.pc.toNat = r ∧ c'.A g m2) :
    ExitGoal (F6.plan img) g m1 rem (.call t r) :=
  ⟨k, x, hk, hpc, h.1, fun m2 hp => ⟨c', hc', hcpc, (h.2 m2 hp).1, (h.2 m2 hp).2, hb m2⟩⟩

/-- A jump to a cut point. -/
theorem at_goal {g : Sig img} {m' : Machine} {rem pc : Nat} (ht : (F6.plan img).tail pc = none)
    {c' : Cut (Sig img)} (hc' : c' ∈ (F6.plan img).cuts) (hpc : m'.pc.toNat = c'.pc)
    (hA : c'.A g m') (hb : c'.budget g m' ≤ rem) : ExitGoal (F6.plan img) g m' rem (.at pc) :=
  ExitGoal.at_cut ht ⟨c', hc', hpc, hA, hb⟩

theorem cutR_ok {pc : Nat} {x : Nat → Option Sym} {A : Machine → Machine → Prop} {B : Nat}
    (h : ∀ m mh, A m mh → Entry img m ∧ Fr m mh ∧ mh.pc.toNat = pc ∧
      ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 → ∀ s, x i.val = some s →
        s.eval (envC m mh c0) = mh.reg i) :
    CutOK (F6.plan img) (cutR pc x A B) := by
  intro g mh hA
  obtain ⟨e, hc, hpc, hx⟩ := h g.m mh hA
  exact ⟨e.nums.wf mh c0 _ _, hc.match e.nums e hx, hc.ro e.nums e, hpc⟩

theorem cur_sub {m mh : Machine} {a : Nat} (h : mh.reg 11 = m.reg 11 + BitVec.ofNat 64 a) :
    mh.reg 11 - m.reg 11 = BitVec.ofNat 64 a := by
  rw [h, BitVec.add_comm, BitVec.add_sub_cancel]

theorem cutL_ok {pc : Nat} {A : Machine → Machine → Prop} {E : Nat}
    (h : ∀ m mh, A m mh → Entry img m ∧ Fr m mh ∧ mh.pc.toNat = pc ∧
      ∃ a, mh.reg 11 = m.reg 11 + BitVec.ofNat 64 a) :
    CutOK (F6.plan img) (cutL pc A E) := by
  intro g mh hA
  obtain ⟨e, hc, hpc, a, h11⟩ := h g.m mh hA
  show Env.WF (envC g.m mh (mh.reg 11 - g.m.reg 11)) (SC xL) ∧
    Match (envC g.m mh (mh.reg 11 - g.m.reg 11)) (SC xL) mh ∧ RodataLoaded img mh ∧
    mh.pc.toNat = pc
  rw [cur_sub h11]
  exact ⟨e.nums.wf mh _ _ _, hc.match e.nums e (xL_ok h11), hc.ro e.nums e, hpc⟩

theorem LInv.c {m mh0 mh : Machine} {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) : mh.reg 11 - m.reg 11 = BitVec.ofNat 64 (o + h + j) :=
  cur_sub hI.cur

/-- The payload bytes left at a loop head. -/
theorem LInv.diff {m mh0 mh : Machine} (n : Nums m) {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) : (mh.reg 12 - mh.reg 11).toNat = p - j := by
  have hfit := hI.fit; have hjp := hI.jp; have hp8 := hI.p8
  rw [hI.last, hI.cur, show o + h + p = o + h + j + (p - j) by omega, ← ofNat_add_ofNat,
    BitVec.add_comm (m.reg 11 + _), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

theorem mem_cut {c : Cut (Sig img)} (h : c ∈ (vcPlan img).cuts) : c ∈ (F6.plan img).cuts := h

end ZesuExec.Fn.F6
