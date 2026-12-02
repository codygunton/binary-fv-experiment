import ZesuExec.Fn.MergeInPlace.C10916.Vc
import ZesuExec.Fn.MergeInPlace.C10916.Auto
import ZesuExec.Fn.Rotate.Cuts
import ZesuExec.Image.Names

/-!
# `sort.block.mergeInPlace__anon_10916`: cut lemmas and leaves

The helpers and tactics are those of `__anon_11564` with the register and slot lists read from
the generated `Gen.lean`; `regs_tac`/`slots_tac` prove a cut's generated lists entry by entry,
so a wrong table entry fails here (rule 17). The searches' comparison is `cmpW` on the limbs
(`ltBy_u256`); `cmp_tac` closes the latch's `t1` from a probe path's conditions.
-/

namespace ZesuExec.Fn.MergeInPlace.C10916

set_option maxRecDepth 8000
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Fn.MergeInPlace
open ZesuExec.Fn.Rotate (revAt rev)

theorem cfg_fs : cfg.fs = 272 := rfl
theorem cfg_key (m : Machine) : cfg.key m = u256Key := rfl
theorem ofInt_m16 : BitVec.ofInt 64 (-16) = w 18446744073709551600 := rfl

/-! ## Environments, as `simp` sees them -/

section
variable (mh : Machine) (r x y lo hi : Nat) (i : Nat)
theorem eN_v : (envN mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eF_v : (envF cfg mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eF_b0 : (envF cfg mh).base 0 = mh.reg 2 := rfl
theorem eP_v : (envP cfg r mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eP_b0 : (envP cfg r mh).base 0 = mh.reg 2 := rfl
theorem eP_b1 : (envP cfg r mh).base 1 = mh.reg (Fin.ofNat 32 r) := rfl
theorem eR_v : (envR3 cfg lo hi mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eR_b0 : (envR3 cfg lo hi mh).base 0 = mh.reg (Fin.ofNat 32 lo) - w 15 := rfl
theorem eR_b1 : (envR3 cfg lo hi mh).base 1 = mh.reg (Fin.ofNat 32 hi) - w 16 := rfl
theorem eR_b2 : (envR3 cfg lo hi mh).base 2 = mh.reg 2 := rfl
theorem e0_v : (env0 cfg mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
end

/-! ## Helpers -/

set_option hygiene false in
/-- A word equation or a `Nat` goal through `toNat` and `omega`. -/
macro "wgoal" : tactic => `(tactic| (
  try apply BitVec.eq_of_toNat_eq
  (simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod]) <;> omega))

theorem mask1 (s : Word) : (BitVec.ofNat 64 0 - (1 : Word)) &&& s = s := by
  rw [show BitVec.ofNat 64 0 - (1 : Word) = BitVec.allOnes 64 by decide]; exact BitVec.allOnes_and
theorem mask0 (s : Word) : (BitVec.ofNat 64 0 - (0 : Word)) &&& s = BitVec.ofNat 64 0 := by simp
/-- `binaryLast`'s mask: `t1 - 1` of a comparison's result. -/
theorem maskL1 (s : Word) : ((1 : Word) + w 18446744073709551615) &&& s = BitVec.ofNat 64 0 := by
  rw [show (1 : Word) + w 18446744073709551615 = 0 by decide]; simp
theorem maskL0 (s : Word) : ((0 : Word) + w 18446744073709551615) &&& s = s := by
  rw [show (0 : Word) + w 18446744073709551615 = BitVec.allOnes 64 by decide]
  exact BitVec.allOnes_and
theorem maskL1' (s : Word) : ((1 : Word) - w 1) &&& s = BitVec.ofNat 64 0 := by
  rw [show (1 : Word) - w 1 = 0 by decide]; simp
theorem maskL0' (s : Word) : ((0 : Word) - w 1) &&& s = s := by
  rw [show (0 : Word) - w 1 = BitVec.allOnes 64 by decide]
  exact BitVec.allOnes_and

theorem ult_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a).ult (w b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem Kstep (s : Nat) (h : 0 < s) : K * (s / 2) + K ≤ K * s := by
  have := Nat.mul_le_mul_left K (show s / 2 + 1 ≤ s by omega)
  rwa [Nat.mul_succ] at this

/-- Two limb differences or-ed are zero exactly when both limbs agree. -/
theorem xor_or_eq_zero (a b c d : Word) : (a ^^^ b ||| c ^^^ d) = 0#64 ↔ a = b ∧ c = d := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     have := congrArg (fun x : Word => x.getLsbD i) h
                     simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor] at this
                     revert this; cases a.getLsbD i <;> cases b.getLsbD i <;>
                       cases c.getLsbD i <;> cases d.getLsbD i <;> simp)
  · rintro ⟨rfl, rfl⟩; simp

/-- An element load of an `SP` cut at register `r` (element `e`). -/
theorem iP {m mh : Machine} {G : Nat → Nat → Byte} {r e off : Nat}
    (hr : mh.reg (Fin.ofNat 32 r) = ptr m + w (32 * e)) (hs : Items m mh G) (he : e < bE m)
    (hoff : off + 8 ≤ 32) : (Sym.init 1 off 8).eval (envP cfg r mh) = leWord (el G e) off :=
  init_el hr hs he hoff

/-- All frame offsets but the slot at `0x58`. -/
def kOut : List Nat := List.range 0x58 ++ List.range' 0x60 0xb0
/-- The frame offsets the rotation's first leaf leaves alone (it writes `0x30 … 0x57`, `0x60`). -/
def kR0 : List Nat := List.range 0x30 ++ List.range' 0x58 8 ++ List.range' 0x68 0xa8
/-- …the second reversal's first leaf (it writes `0x28`, `0x38`, `0x60`). -/
def kS0 : List Nat :=
  List.range 0x28 ++ List.range' 0x30 8 ++ List.range' 0x40 0x20 ++ List.range' 0x68 0xa8
/-- …a swap of the first two reversals (it spills to `0x68 … 0xa7`). -/
def kSw : List Nat := List.range' 8 0x20 ++ List.range' 0x28 0x40 ++ List.range' 0xa8 0x68
/-- …a swap of the third reversal (it spills to `0x60 … 0xa7`). -/
def kT : List Nat := List.range' 8 0x20 ++ List.range' 0x28 0x38 ++ List.range' 0xa8 0x68

set_option hygiene false in
/-- A symbolic value under the cut's environment: registers by `hR`, loads by `hI`. -/
macro "sevl" : tactic => `(tactic| (
  simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eF_v, eF_b0, eP_v, eP_b0, eP_b1, eR_v, eR_b0, eR_b1, eR_b2, e0_v,
    hI, hR, Fin.reduceOfNat, Fin.isValue, ofInt_m16, Rotate.add_big, Rotate.mul_big,
    Rotate.add_neg', Nat.reducePow, Nat.reduceSub, BitVec.ofInt_ofNat, mask0, mask1, maskL0, maskL1,
    maskL0', maskL1',
    ↓reduceIte, Bool.false_eq_true]))

set_option hygiene false in
/-- `m'.reg r = v` from the leaf's symbolic value of `r`. -/
macro "rgoal" : tactic => `(tactic| (
  rw [reg_at hm' _]
  simp (disch := decide) only [SState.reg, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceEqDiff, if_false]
  sevl))

set_option hygiene false in
/-- A cut's generated register list, entry by entry. -/
macro "regs_tac" : tactic => `(tactic| (
  simp only [gR_cOut, gR_cFv, gR_cF, gR_cFp, gR_cFj, gR_cR0, gR_cR1, gR_cS1, gR_cT1, gR_cLv, gR_cL,
    gR_cLp, gR_cLj, List.cons_append, List.nil_append, RegsAre]
  and_intros <;> first | exact True.intro | (rgoal <;> wgoal)))

set_option hygiene false in
/-- A cut's generated slot list from the slot facts in context. -/
macro "slots_tac" : tactic => `(tactic| (
  simp only [gS_common, gS_cFv, gS_cF, gS_cFp, gS_cFj, gS_cR0, gS_cR1, gS_cS0, gS_cS1, gS_cT0,
    gS_cT1, gS_cJ, gS_cLv, gS_cL, gS_cLp, gS_cLj, SlotsAre]
  and_intros <;> first | exact True.intro | assumption))

set_option hygiene false in
/-- The leaf's conditions as `Nat` facts. -/
macro "conds_tac" : tactic => `(tactic| (
  try simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    List.not_mem_nil, false_implies, implies_true, and_true] at hc
  try simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eF_v, eF_b0, eP_v, eP_b0, eP_b1, eR_v, eR_b0, eR_b1, eR_b2, e0_v,
    hI, hR, Fin.reduceOfNat, Fin.isValue, ofInt_m16, Rotate.add_big, Rotate.mul_big,
    Rotate.add_neg', Nat.reducePow, Nat.reduceSub, BitVec.ofInt_ofNat,
    BitVec.ult, bne_iff_ne, beq_iff_eq, ne_eq, Bool.not_eq_true, decide_eq_true_eq, mask0, mask1,
    maskL0, maskL1, maskL0', maskL1',
    decide_eq_false_iff_not, Bool.not_eq_true'] at hc
  try simp only [BitVec.toNat_eq] at hc
  try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod] at hc
  try simp (disch := omega) only [Nat.mod_eq_of_lt, Rotate.wsub_mod] at hc))

set_option hygiene false in
/-- A probe path's conditions as word facts (limb equalities), for `cmp_tac`. -/
macro "pconds_tac" : tactic => `(tactic| (
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    List.not_mem_nil, false_implies, implies_true, and_true] at hc
  simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eP_v, eP_b0, eP_b1, hI, hR, Fin.reduceOfNat, Fin.isValue, bne_iff_ne, beq_iff_eq, ne_eq,
    xor_or_eq_zero, not_and] at hc))

set_option hygiene false in
/-- A budget inequality: the budget definitions unfolded, the registers of the cut's machine
(`hR`), of the leaf's (`hm'`) and the slots (`hQ`) read off, then `omega`. -/
macro "bud" : tactic => `(tactic| (
  try dsimp only
  simp only [bOut, bFv, bF, bFp, bFj, bR0, bR1, bS0, bS1, bT0, bT1, bJ, bLv, bL, bLp, bLj, Q, QS,
    QL, ROT, LST, Rb, N, ix, bound]
  try simp only [hQ]
  try simp (disch := decide) only [Rotate.reg_of_lt hm']
  try simp (disch := decide) only [SState.reg, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceEqDiff, if_false]
  try sevl
  try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod]
  try simp (disch := omega) only [Nat.mod_eq_of_lt, Rotate.wsub_mod]
  try simp (disch := omega) only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left, Nat.mul_div_cancel]
  omega))

/-- A keep-list check over slot lists that mention the machine: the offsets are literal. -/
macro "kdec" : tactic => `(tactic| (
  try simp only [gS_common, gS_cFv, gS_cF, gS_cFp, gS_cFj, gS_cR0, gS_cR1, gS_cS0, gS_cS1, gS_cT0,
    gS_cT1, gS_cJ, gS_cLv, gS_cL, gS_cLp, gS_cLj, List.cons_append, List.nil_append, List.all_cons,
    List.all_nil, Bool.and_true]
  decide))

set_option hygiene false in
/-- Name the facts every leaf uses: bounds, `sp`, the registers `hR`. -/
macro "lprep" : tactic => `(tactic| (
  have hfit := pre_hfit hpre
  have hbe := pre_bE hpre
  have hram := pre_items hpre
  have hfr := pre_frame hpre
  have h2 : mh.reg 2 = frame cfg m := hcom.2.1
  have hR := And.intro h2 hr
  simp only [RegsAre, gR_cOut, gR_cFv, gR_cF, gR_cFp, gR_cFj, gR_cR0, gR_cR1, gR_cS1, gR_cT1,
    gR_cLv, gR_cL, gR_cLp, gR_cLj, List.cons_append, List.nil_append, Fin.reduceOfNat,
    and_true] at hR
  simp only [cfg_fs, Layout.ramLo, Layout.ramHi] at hram hfr
  have hI : True := trivial
  have hQ : True := trivial))

theorem sl_same {m mh m' : Machine} (hc : Common cfg m mh) (hc' : Common cfg m m')
    (hall : ∀ a, m'.mem a = mh.mem a) (off : Nat) : sl m' off = sl mh off := by
  unfold sl u64; rw [hc'.2.1, hc.2.1]; simp only [hall]

theorem AsL.same {m mh m' : Machine} {as : Nat} (hc : Common cfg m mh) (hc' : Common cfg m m')
    (hall : ∀ a, m'.mem a = mh.mem a) (h : AsL mh as) : AsL m' as := by
  unfold AsL at *; rw [sl_same hc hc' hall, sl_same hc hc' hall, sl_same hc hc' hall]; exact h

theorem sl_of {m m' : Machine} {off : Nat} {v : Word} (hc : Common cfg m m')
    (hv : FrameU64 m' (f m) off v) : sl m' off = v.toNat := by
  unfold sl; rw [hc.2.1]; exact u64_frame hv

set_option hygiene false in
/-- A slot an `SF` leaf writes with the value `v` (registers `hR`, loads `hI`). -/
macro "slotF" v:term : tactic => `(tactic| exact slot_at hm' (r := 0) (v := $v) (by decide)
    (by simp [envF, entryEnv, Env.size, cfg_fs]) (by decide) (by rw [eF_b0, h2]) (by sevl <;> wgoal))

theorem w_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : w a = w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem entry_bound {m : Machine} (h : Pre cfg m) : Qf (bE m) (aS m) (Rb m) + Rb m + 100 ≤ bound := by
  have hbe := pre_bE h
  have hN : N m ≤ 2 ^ 24 := by unfold N; omega
  have hR : Rb m ≤ 2 ^ 62 := by unfold Rb ROT LST K; omega
  have hQ : Qf (bE m) (aS m) (Rb m) ≤ 2 ^ 24 * 2 ^ 62 := by
    unfold Qf; exact Nat.mul_le_mul (by omega) hR
  unfold bound; omega

set_option hygiene false in
/-- The latch's `t1 = if ltBy … then 1 else 0` from a probe path's limb conditions `hc`. -/
macro "cmp_tac" : tactic => `(tactic| (
  rw [ltBy_u256]; unfold cmpW; clear hm' hso
  repeat' split
  all_goals simp_all))

set_option hygiene false in
/-- `regs_tac` for a latch, whose `t1` is the comparison's result. -/
macro "regs_cmp" : tactic => `(tactic| (
  simp only [gR_cFj, gR_cLj, List.cons_append, List.nil_append, RegsAre]
  and_intros <;> first | exact True.intro | (rgoal <;> first | wgoal | cmp_tac)))

/-! ## Cut points and the return (tier 1, plan S27 dispatch) -/

theorem R10916.cut_0 : CutOK R10916.plan R10916.plan.cuts[0]! := by
  cut_intro
  rintro g m ⟨rfl, hpc, hP⟩
  obtain ⟨h1, h2⟩ := cut0_facts hP
  exact ⟨h1, h2, hP.1, hpc⟩

theorem R10916.cut_7c : CutOK R10916.plan R10916.plan.cuts[1]! := by
  cut_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem R10916.cut_94 : CutOK R10916.plan R10916.plan.cuts[2]! := by
  cut_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, hI, -, hlt, hlt2, -, hRegs⟩
  have hr : mh.reg (Fin.ofNat 32 13) = ptr m + w (32 * as) := by
    simp only [gR_cFv, RegsAre] at hRegs
    exact hRegs.2.2.2.2.2.1
  have hf := cutP_facts (extra := []) hpre hcom hI (by omega) hr (by simp)
  exact ⟨hf.1, hf.2, hcom.1, hpc⟩

theorem R10916.cut_cc : CutOK R10916.plan R10916.plan.cuts[3]! := by
  cut_intro
  rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩
  exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩

theorem R10916.cut_e0 : CutOK R10916.plan R10916.plan.cuts[4]! := by
  cut_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hsl⟩, G, as, ae, curr, size, hitems, hfirst, hsz, hsl2, hregs⟩
  simp only [RegsAre, gR_cFp] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h6, -⟩ := hregs
  have he : curr + size / 2 < bE m := by
    unfold FirstS First at hfirst
    omega
  obtain ⟨hwf, hm⟩ := cutP_facts (extra := []) hpre hcom hitems he h6 (by simp)
  exact ⟨hwf, hm, hcom.1, hpc⟩

theorem R10916.cut_b0 : CutOK R10916.plan R10916.plan.cuts[5]! := by
  cut_intro
  rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩
  exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩

theorem R10916.cut_13c : CutOK R10916.plan R10916.plan.cuts[6]! := by
  cut_intro
  rintro m mh ⟨⟨hp, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hp hcom).1, (cutF_facts hp hcom).2, hcom.1, hpc⟩

theorem R10916.cut_188 : CutOK R10916.plan R10916.plan.cuts[7]! := by
  cut_intro
  rintro g m ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, mid, i, hI, hM, hi, -, hR⟩
  simp only [gR_cR1, RegsAre] at hR
  obtain ⟨h7, h28, -⟩ := hR
  have hae : ae ≤ bE g := by
    have := hM.1
    unfold Round at this
    omega
  have hne : as + i ≠ ae - 1 - i := by omega
  obtain ⟨hw, hm⟩ := cutR3_facts hpre hcom hI (by omega) (by omega) hne h7 h28
  exact ⟨hw, hm, hcom.1, hpc⟩

theorem R10916.cut_398 : CutOK R10916.plan R10916.plan.cuts[8]! := by
  cut_intro
  intro m mh h
  obtain ⟨hA, -⟩ := h
  obtain ⟨hpre, hpc, hcom, -⟩ := hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem R10916.cut_3e8 : CutOK R10916.plan R10916.plan.cuts[9]! := by
  cut_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, mid, i, hs, hmr, hi, -, hr⟩
  simp only [RegsAre, gR_cS1] at hr
  obtain ⟨hlo, hhi, -⟩ := hr
  have hmid : mid ≤ bE m := by
    simp_all [MidR, Round, First]
  have h1 : ae + i < bE m := by omega
  have h2 : mid - 1 - i < bE m := by omega
  have hne : ae + i ≠ mid - 1 - i := by omega
  obtain ⟨hwf, hmat⟩ := cutR3_facts hpre hcom hs h1 h2 hne hlo hhi
  exact ⟨hwf, hmat, hcom.1, hpc⟩

theorem R10916.cut_5f8 : CutOK R10916.plan R10916.plan.cuts[10]! := by
  cut_intro
  intro g mh h
  obtain ⟨⟨hP, hpc, hcom, _⟩, _⟩ := h
  exact ⟨(cutF_facts hP hcom).1, (cutF_facts hP hcom).2, hcom.1, hpc⟩

theorem R10916.cut_62c : CutOK R10916.plan R10916.plan.cuts[11]! := by
  cut_intro
  rintro g mh ⟨⟨hpre, hpc, hcom, _⟩, G, a0, ae, mid, i, hitems, hmid, hlt, hsl, hrg⟩
  simp only [RegsAre, gR_cT1] at hrg
  obtain ⟨h5, h6, _⟩ := hrg
  have hmidb : mid ≤ bE g := by
    simp only [MidR, First] at hmid
    omega
  have hb1 : a0 + i < bE g := by omega
  have hb2 : mid - 1 - i < bE g := by omega
  have hne : a0 + i ≠ mid - 1 - i := by omega
  obtain ⟨hwf, hm⟩ := cutR3_facts (c := cfg) (lo := 5) (hi := 6) (e₁ := a0 + i) (e₂ := mid - 1 - i)
    hpre hcom hitems hb1 hb2 hne h5 h6
  exact ⟨hwf, hm, hcom.1, hpc⟩

theorem R10916.cut_844 : CutOK R10916.plan R10916.plan.cuts[12]! := by
  cut_intro
  intro m mh h
  obtain ⟨hP, hpc, hcom, _⟩ := h.1
  exact ⟨(cutF_facts hP hcom).1, (cutF_facts hP hcom).2, hcom.1, hpc⟩

theorem R10916.cut_874 : CutOK R10916.plan R10916.plan.cuts[13]! := by
  cut_intro
  rintro g m ⟨⟨hP, hpc, hcom, -⟩, G, as, ae, hit, hj, hae, -, -, hr⟩
  obtain ⟨-, -, hr13, -⟩ := hr
  have hlt : as < bE g := by
    have := hj.2.1
    omega
  obtain ⟨hw, hm⟩ := cutP_facts (extra := []) hP hcom hit hlt hr13 (by intro p hp; simp at hp)
  exact ⟨hw, hm, hcom.1, hpc⟩

theorem R10916.cut_8ac : CutOK R10916.plan R10916.plan.cuts[14]! := by
  cut_intro
  rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩
  exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩

theorem R10916.cut_8c0 : CutOK R10916.plan R10916.plan.cuts[15]! := by
  cut_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, curr, size, hItems, hLast, hpos, hAs, -, hRegs⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h6, -⟩ := hRegs
  have hae := hLast.2.1
  have hb := hLast.2.2
  have he : curr + size / 2 < bE m := by
    have := hb.2.1
    omega
  have hP := cutP_facts (extra := []) hpre hcom hItems he h6 (by intro p hp; cases hp)
  exact ⟨hP.1, hP.2, hcom.1, hpc⟩

theorem R10916.cut_890 : CutOK R10916.plan R10916.plan.cuts[16]! := by
  cut_intro
  rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩
  exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩

theorem R10916.cut_91c : CutOK R10916.plan R10916.plan.cuts[17]! := by
  cut_intro
  rintro m mh ⟨hpre, hpc, hcom, -⟩
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

theorem R10916.leaf_91c_0 : LeafGoal R10916.plan R10916.plan.cuts[17]! (R10916.plan.leaves addr% R10916 + 0x91c)[0]! := by
  leaf_intro
  rintro m mh ⟨hpre, hpc, hcom, G, hs, hmg⟩ -
  refine ⟨?_, by simp, fun m' hm' he hso => ?_⟩
  · have := hpre.2.2.1
    simp [Oblig.holds, Sym.eval, BinOp.eval, envE, Env.setVars, entryEnv]
    simpa [RetAligned] using this
  · dsimp only at hm' he hso
    exit_intro
    exact epi_post hpre hcom hs hmg hm' hso he (by decide)

/-! ## Outer loop head -/

theorem R10916.leaf_7c_0 : LeafGoal R10916.plan R10916.plan.cuts[1]! (R10916.plan.leaves addr% R10916 + 0x7c)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kOut) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h58 : FrameU64 m' (f m) 0x58 (w (32 * as)) := by slotF (.bin .sll (.var 30) (.lit 5))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, bE m, hst.2.1,
      ⟨hRd, has, first_empty (by omega)⟩, by slots_tac, by regs_tac⟩
  · bud

theorem R10916.leaf_7c_1 : LeafGoal R10916.plan R10916.plan.cuts[1]! (R10916.plan.leaves addr% R10916 + 0x7c)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  lprep
  conds_tac
  have hKN := Nat.mul_le_mul_left K (show bE m - ae ≤ bE m - aS m by omega)
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kOut) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h58 : FrameU64 m' (f m) 0x58 (w (32 * as)) := by slotF (.bin .sll (.var 30) (.lit 5))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, hst.2.1, hRd, has, by omega,
      by slots_tac, by regs_tac⟩
  · bud

/-! ## `binaryFirst`: the value, the head -/

theorem R10916.leaf_94_0 : LeafGoal R10916.plan R10916.plan.cuts[2]! (R10916.plan.leaves addr% R10916 + 0x94)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hRd, has, hae, hsl, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  lprep
  have h13 := hr.get (r := 13) (v := ptr m + w (32 * as)) (by simp [gR_cFv])
  have hI := And.intro (iP h13 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h13 hs (off := 8) (by omega) (by omega)) (And.intro (iP h13 hs (off := 16) (by omega)
      (by omega)) (iP h13 hs (off := 24) (by omega) (by omega))))
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, ae, bE m - ae, items_keep hs hst.2,
      ⟨hRd, has, first_init (by omega)⟩, by omega, hsl.same hst.2, by regs_tac⟩
  · bud

theorem R10916.leaf_cc_0 : LeafGoal R10916.plan R10916.plan.cuts[3]! (R10916.plan.leaves addr% R10916 + 0xcc)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have hk := Kstep size hsz
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, by regs_tac⟩
  · bud

/-! ## `binaryFirst`: the probe and the limb comparison -/

theorem R10916.leaf_e0_0 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_e0_1 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_e0_2 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[2]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_e0_3 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[3]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_e0_4 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[4]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  exact absurd hc.2.2.2 hc.1

theorem R10916.leaf_e0_5 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[5]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_e0_6 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[6]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  exact absurd hc.2.2.2 hc.1

theorem R10916.leaf_e0_7 : LeafGoal R10916.plan R10916.plan.cuts[4]! (R10916.plan.leaves addr% R10916 + 0xe0)[7]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hFS, hsz, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hFS
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cFp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hFS, hsz,
      hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

/-! ## `binaryFirst`: the latch -/

theorem R10916.leaf_b0_0 : LeafGoal R10916.plan R10916.plan.cuts[5]! (R10916.plan.leaves addr% R10916 + 0xb0)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, ⟨hRd, has, hf⟩, hsz, hsl, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  simp only [cfg_key] at hf'
  cases hlt : ltBy u256Key (el G (curr + size / 2)) (el G as) <;>
    simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' <;> lprep <;>
    simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hR <;> conds_tac <;>
    rw [show size / 2 = 0 by omega] at hf' <;>
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩ <;> dsimp only at hm' he hso <;>
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide) <;>
    simp only [ExitOk] at he <;> exit_intro <;> dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, items_keep hs hst.2, ⟨hRd, has, hf'⟩,
      hsl.same hst.2, by regs_tac⟩
  · bud
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr + size % 2 + 0, items_keep hs hst.2,
      ⟨hRd, has, hf'⟩, hsl.same hst.2, by regs_tac⟩
  · bud

theorem R10916.leaf_b0_1 : LeafGoal R10916.plan R10916.plan.cuts[5]! (R10916.plan.leaves addr% R10916 + 0xb0)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, ⟨hRd, has, hf⟩, hsz, hsl, hr⟩ hc
  obtain ⟨r1, r2, r3, -⟩ := id hRd
  obtain ⟨f1, f2, -, -⟩ := id hf
  have hf' := first_step (round_sortedB hRd) hf hsz
  simp only [cfg_key] at hf'
  cases hlt : ltBy u256Key (el G (curr + size / 2)) (el G as) <;>
    simp only [hlt, Bool.false_eq_true, if_false, if_true] at hf' <;> lprep <;>
    simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hR <;> conds_tac <;>
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩ <;> dsimp only at hm' he hso <;>
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide) <;>
    simp only [ExitOk] at he <;> exit_intro <;> dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size / 2, items_keep hs hst.2,
      ⟨hRd, has, hf'⟩, by omega, hsl.same hst.2, by regs_tac⟩
  · bud
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr + size % 2 + size / 2, size / 2,
      items_keep hs hst.2, ⟨hRd, has, hf'⟩, by omega, hsl.same hst.2, by regs_tac⟩
  · bud

/-! ## The rotation: the first reversal -/

theorem R10916.leaf_13c_0 : LeafGoal R10916.plan R10916.plan.cuts[6]! (R10916.plan.leaves addr% R10916 + 0x13c)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kR0) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h58 := frame_keep hst.2.2 (by decide) (hsl.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cR0]))
  have h48 : FrameU64 m' (f m) 0x48 (w mid) := by slotF (.var 31)
  have h50 : FrameU64 m' (f m) 0x50 (w as) := by slotF (.var 30)
  have h38 : FrameU64 m' (f m) 0x38 (w (ae - as)) := by slotF (.bin .sub (.var 9) (.var 30))
  have h30 : FrameU64 m' (f m) 0x30 (w ae) := by slotF (.var 9)
  have h40 : FrameU64 m' (f m) 0x40 (w (32 * ae)) := by slotF (.bin .sll (.var 9) (.lit 5))
  have hQ := And.intro (sl_of hst.1 h48) (And.intro (sl_of hst.1 h50) (sl_of hst.1 h30))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    rw [Rotate.rev_short _ (by omega)]; exact hst.2.1
  · bud

theorem R10916.leaf_13c_1 : LeafGoal R10916.plan R10916.plan.cuts[6]! (R10916.plan.leaves addr% R10916 + 0x13c)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cR0])
  have hI := And.intro (init_F (c := cfg) h2 (hb.get (off := 0x20) (v := ptr m + w 15) (by simp [gS_common])))
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m - w 16) (by simp [gS_common])))
      (init_F (c := cfg) h2 s58))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kR0) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h58 := frame_keep hst.2.2 (by decide) s58
  have h48 : FrameU64 m' (f m) 0x48 (w mid) := by slotF (.var 31)
  have h50 : FrameU64 m' (f m) 0x50 (w as) := by slotF (.var 30)
  have h38 : FrameU64 m' (f m) 0x38 (w (ae - as)) := by slotF (.bin .sub (.var 9) (.var 30))
  have h30 : FrameU64 m' (f m) 0x30 (w ae) := by slotF (.var 9)
  have h40 : FrameU64 m' (f m) 0x40 (w (32 * ae)) := by slotF (.bin .sll (.var 9) (.lit 5))
  have h60 : FrameU64 m' (f m) 0x60 (ptr m + w (32 * (as + (ae - as) / 2) + 15)) := by
    slotF (.bin .add (.bin .add (.init 0 32 8) (.init 0 88 8))
      (.bin .sll (.bin .srl (.bin .sub (.var 9) (.var 30)) (.lit 1)) (.lit 5)))
  have hQ := And.intro (sl_of hst.1 h48) (And.intro (sl_of hst.1 h50) (And.intro (sl_of hst.1 h30)
    (sl_of hst.1 h60)))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, 0, ?_, hM, by omega,
      by slots_tac, by regs_tac⟩
    rw [Rotate.revAt_zero]; exact hst.2.1
  · bud

theorem R10916.leaf_188_0 : LeafGoal R10916.plan R10916.plan.cuts[7]! (R10916.plan.leaves addr% R10916 + 0x188)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s60 := hsl.get (off := 0x60) (v := ptr m + w (32 * (as + (ae - as) / 2) + 15)) (by simp [gS_cR1])
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cR1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cR1])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cR1])
  have hI := init_R3 (c := cfg) (lo := 7) (hi := 28) h2 s60
  have hQ := And.intro (sl_of hcom s60) (And.intro (sl_of hcom s48) (And.intro (sl_of hcom s30)
    (sl_of hcom s50)))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kSw) (e₁ := as + i) (e₂ := as + (ae - as - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 7) (v := ptr m + w (32 * (as + i) + 15)) (by simp [gR_cR1]))
    (by rw [show as + (ae - as - 1 - i) = ae - 1 - i by omega]
        exact hr.get (r := 28) (v := ptr m + w (32 * (ae - 1 - i) + 16)) (by simp [gR_cR1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t60 := hk.get (off := 0x60) (v := ptr m + w (32 * (as + (ae - as) / 2) + 15)) (by simp [gS_cR1])
  have t48 := hk.get (off := 0x48) (v := w mid) (by simp [gS_cR1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cR1])
  have t30 := hk.get (off := 0x30) (v := w ae) (by simp [gS_cR1])
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t60) (And.intro (sl_of hst.1 t48)
    (And.intro (sl_of hst.1 t30) (sl_of hst.1 t50))))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, i + 1, hit, hM, by omega,
      hk, by regs_tac⟩
  · bud

theorem R10916.leaf_188_1 : LeafGoal R10916.plan R10916.plan.cuts[7]! (R10916.plan.leaves addr% R10916 + 0x188)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s60 := hsl.get (off := 0x60) (v := ptr m + w (32 * (as + (ae - as) / 2) + 15)) (by simp [gS_cR1])
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cR1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cR1])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cR1])
  have hI := init_R3 (c := cfg) (lo := 7) (hi := 28) h2 s60
  have hQ := And.intro (sl_of hcom s60) (And.intro (sl_of hcom s48) (And.intro (sl_of hcom s30)
    (sl_of hcom s50)))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kSw) (e₁ := as + i) (e₂ := as + (ae - as - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 7) (v := ptr m + w (32 * (as + i) + 15)) (by simp [gR_cR1]))
    (by rw [show as + (ae - as - 1 - i) = ae - 1 - i by omega]
        exact hr.get (r := 28) (v := ptr m + w (32 * (ae - 1 - i) + 16)) (by simp [gR_cR1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t58 := hk.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cR1])
  have t48 := hk.get (off := 0x48) (v := w mid) (by simp [gS_cR1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cR1])
  have t30 := hk.get (off := 0x30) (v := w ae) (by simp [gS_cR1])
  have t38 := hk.get (off := 0x38) (v := w (ae - as)) (by simp [gS_cR1])
  have t40 := hk.get (off := 0x40) (v := w (32 * ae)) (by simp [gS_cR1])
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t48) (And.intro (sl_of hst.1 t30) (sl_of hst.1 t50)))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    rw [← Rotate.revAt_full, show (ae - as) / 2 = i + 1 by omega]; exact hit
  · bud

/-! ## The rotation: the second reversal -/

theorem R10916.leaf_398_0 : LeafGoal R10916.plan R10916.plan.cuts[8]! (R10916.plan.leaves addr% R10916 + 0x398)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cS0])
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cS0])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cS0])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cS0])
  have s38 := hsl.get (off := 0x38) (v := w (ae - as)) (by simp [gS_cS0])
  have hI := And.intro (init_F (c := cfg) h2 s48) (And.intro (init_F (c := cfg) h2 s50)
    (init_F (c := cfg) h2 s38))
  have hQ := And.intro (sl_of hcom s48) (And.intro (sl_of hcom s30) (sl_of hcom s50))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kS0) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t58 := frame_keep hst.2.2 (by decide) s58
  have t48 := frame_keep hst.2.2 (by decide) s48
  have t50 := frame_keep hst.2.2 (by decide) s50
  have t30 := frame_keep hst.2.2 (by decide) s30
  have h28 : FrameU64 m' (f m) 0x28 (w (mid - as)) := by
    slotF (.bin .sub (.init 0 72 8) (.init 0 80 8))
  have h38 : FrameU64 m' (f m) 0x38 (w (32 * mid)) := by slotF (.bin .sll (.init 0 72 8) (.lit 5))
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t50) (sl_of hst.1 h28))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    rw [Rotate.rev_short (rev as (ae - as) G) (by omega)]; exact hst.2.1
  · bud

theorem R10916.leaf_398_1 : LeafGoal R10916.plan R10916.plan.cuts[8]! (R10916.plan.leaves addr% R10916 + 0x398)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cS0])
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cS0])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cS0])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cS0])
  have s38 := hsl.get (off := 0x38) (v := w (ae - as)) (by simp [gS_cS0])
  have s40 := hsl.get (off := 0x40) (v := w (32 * ae)) (by simp [gS_cS0])
  have hI := And.intro (init_F (c := cfg) h2 s48) (And.intro (init_F (c := cfg) h2 s50)
    (And.intro (init_F (c := cfg) h2 s38) (And.intro (init_F (c := cfg) h2 s40)
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 0x20) (v := ptr m + w 15) (by simp [gS_common])))
      (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m - w 16) (by simp [gS_common])))))))
  have hQ := And.intro (sl_of hcom s48) (And.intro (sl_of hcom s30) (sl_of hcom s50))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kS0) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t58 := frame_keep hst.2.2 (by decide) s58
  have t48 := frame_keep hst.2.2 (by decide) s48
  have t50 := frame_keep hst.2.2 (by decide) s50
  have t30 := frame_keep hst.2.2 (by decide) s30
  have t40 := frame_keep hst.2.2 (by decide) s40
  have h28 : FrameU64 m' (f m) 0x28 (w (mid - as)) := by
    slotF (.bin .sub (.init 0 72 8) (.init 0 80 8))
  have h38 : FrameU64 m' (f m) 0x38 (w (32 * mid)) := by slotF (.bin .sll (.init 0 72 8) (.lit 5))
  have h60 : FrameU64 m' (f m) 0x60 (ptr m + w (32 * (ae + (mid - ae) / 2) + 15)) := by
    slotF (.bin .add (.bin .add (.init 0 32 8) (.init 0 64 8))
      (.bin .sll (.bin .srl (.bin .sub (.bin .sub (.init 0 72 8) (.init 0 80 8)) (.init 0 56 8))
        (.lit 1)) (.lit 5)))
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t50) (And.intro (sl_of hst.1 h28)
    (sl_of hst.1 h60)))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, 0, ?_, hM, by omega,
      by slots_tac, by regs_tac⟩
    rw [Rotate.revAt_zero]; exact hst.2.1
  · bud

theorem R10916.leaf_3e8_0 : LeafGoal R10916.plan R10916.plan.cuts[9]! (R10916.plan.leaves addr% R10916 + 0x3e8)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s60 := hsl.get (off := 0x60) (v := ptr m + w (32 * (ae + (mid - ae) / 2) + 15)) (by simp [gS_cS1])
  have s28 := hsl.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cS1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cS1])
  have hI := init_R3 (c := cfg) (lo := 28) (hi := 29) h2 s60
  have hQ := And.intro (sl_of hcom s60) (And.intro (sl_of hcom s28) (sl_of hcom s50))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kSw) (e₁ := ae + i) (e₂ := ae + (mid - ae - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 28) (v := ptr m + w (32 * (ae + i) + 15)) (by simp [gR_cS1]))
    (by rw [show ae + (mid - ae - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 29) (v := ptr m + w (32 * (mid - 1 - i) + 16)) (by simp [gR_cS1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t60 := hk.get (off := 0x60) (v := ptr m + w (32 * (ae + (mid - ae) / 2) + 15)) (by simp [gS_cS1])
  have t28 := hk.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cS1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cS1])
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t60) (And.intro (sl_of hst.1 t28)
    (sl_of hst.1 t50)))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, i + 1, hit, hM, by omega,
      hk, by regs_tac⟩
  · bud

theorem R10916.leaf_3e8_1 : LeafGoal R10916.plan R10916.plan.cuts[9]! (R10916.plan.leaves addr% R10916 + 0x3e8)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s60 := hsl.get (off := 0x60) (v := ptr m + w (32 * (ae + (mid - ae) / 2) + 15)) (by simp [gS_cS1])
  have s28 := hsl.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cS1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cS1])
  have hI := init_R3 (c := cfg) (lo := 28) (hi := 29) h2 s60
  have hQ := And.intro (sl_of hcom s60) (And.intro (sl_of hcom s28) (sl_of hcom s50))
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kSw) (e₁ := ae + i) (e₂ := ae + (mid - ae - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 28) (v := ptr m + w (32 * (ae + i) + 15)) (by simp [gR_cS1]))
    (by rw [show ae + (mid - ae - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 29) (v := ptr m + w (32 * (mid - 1 - i) + 16)) (by simp [gR_cS1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t58 := hk.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cS1])
  have t48 := hk.get (off := 0x48) (v := w mid) (by simp [gS_cS1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cS1])
  have t30 := hk.get (off := 0x30) (v := w ae) (by simp [gS_cS1])
  have t28 := hk.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cS1])
  have t38 := hk.get (off := 0x38) (v := w (32 * mid)) (by simp [gS_cS1])
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t28) (sl_of hst.1 t50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    rw [← Rotate.revAt_full, show (mid - ae) / 2 = i + 1 by omega]; exact hit
  · bud

/-! ## The rotation: the third reversal -/

theorem R10916.leaf_5f8_0 : LeafGoal R10916.plan R10916.plan.cuts[10]! (R10916.plan.leaves addr% R10916 + 0x5f8)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cT0])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cT0])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cT0])
  have s28 := hsl.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cT0])
  have hI := init_F (c := cfg) h2 s28
  have hQ := And.intro (sl_of hcom s28) (sl_of hcom s50)
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro hQ (sl_of hst.1 (s50.keep fun _ _ => hst.2 _))
  have t48 := s48.keep fun _ _ => hst.2 _
  have t50 := s50.keep fun _ _ => hst.2 _
  have t30 := s30.keep fun _ _ => hst.2 _
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    unfold R3; rw [Rotate.rev_short (rev ae (mid - ae) (rev as (ae - as) G)) (by omega)]
    exact items_keep hs hst.2
  · bud

theorem R10916.leaf_5f8_1 : LeafGoal R10916.plan R10916.plan.cuts[10]! (R10916.plan.leaves addr% R10916 + 0x5f8)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := w (32 * as)) (by simp [gS_cT0])
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cT0])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cT0])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cT0])
  have s28 := hsl.get (off := 0x28) (v := w (mid - as)) (by simp [gS_cT0])
  have s38 := hsl.get (off := 0x38) (v := w (32 * mid)) (by simp [gS_cT0])
  have hI := And.intro (init_F (c := cfg) h2 s28) (And.intro (init_F (c := cfg) h2 s58)
    (And.intro (init_F (c := cfg) h2 s38)
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 0x20) (v := ptr m + w 15) (by simp [gS_common])))
      (init_F (c := cfg) h2 (hb.get (off := 0x18) (v := ptr m - w 16) (by simp [gS_common]))))))
  have hQ := And.intro (sl_of hcom s28) (sl_of hcom s50)
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_frame (keep := kOut) hpre hcom hs hm' hso rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have t48 := frame_keep hst.2.2 (by decide) s48
  have t50 := frame_keep hst.2.2 (by decide) s50
  have t30 := frame_keep hst.2.2 (by decide) s30
  have t28 := frame_keep hst.2.2 (by decide) s28
  have t38 := frame_keep hst.2.2 (by decide) s38
  have h58 : FrameU64 m' (f m) 0x58 (ptr m + w (32 * (as + (mid - as) / 2) + 15)) := by
    slotF (.bin .add (.bin .add (.init 0 32 8) (.init 0 88 8))
      (.bin .sll (.bin .srl (.init 0 40 8) (.lit 1)) (.lit 5)))
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t50) (sl_of hst.1 h58))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, 0, ?_, hM, by omega,
      by slots_tac, by regs_tac⟩
    rw [Rotate.revAt_zero]; exact hst.2.1
  · bud

theorem R10916.leaf_62c_0 : LeafGoal R10916.plan R10916.plan.cuts[11]! (R10916.plan.leaves addr% R10916 + 0x62c)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := ptr m + w (32 * (as + (mid - as) / 2) + 15)) (by simp [gS_cT1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cT1])
  have hI := init_R3 (c := cfg) (lo := 5) (hi := 6) h2 s58
  have hQ := And.intro (sl_of hcom s58) (sl_of hcom s50)
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kT) (e₁ := as + i) (e₂ := as + (mid - as - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 5) (v := ptr m + w (32 * (as + i) + 15)) (by simp [gR_cT1]))
    (by rw [show as + (mid - as - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 6) (v := ptr m + w (32 * (mid - 1 - i) + 16)) (by simp [gR_cT1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t58 := hk.get (off := 0x58) (v := ptr m + w (32 * (as + (mid - as) / 2) + 15)) (by simp [gS_cT1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cT1])
  have hQ := And.intro hQ (And.intro (sl_of hst.1 t58) (sl_of hst.1 t50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, i + 1, hit, hM, by omega,
      hk, by regs_tac⟩
  · bud

theorem R10916.leaf_62c_1 : LeafGoal R10916.plan R10916.plan.cuts[11]! (R10916.plan.leaves addr% R10916 + 0x62c)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, i, hs, hM, hi, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s58 := hsl.get (off := 0x58) (v := ptr m + w (32 * (as + (mid - as) / 2) + 15)) (by simp [gS_cT1])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cT1])
  have hI := init_R3 (c := cfg) (lo := 5) (hi := 6) h2 s58
  have hQ := And.intro (sl_of hcom s58) (sl_of hcom s50)
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_swap3 (keep := kT) (e₁ := as + i) (e₂ := as + (mid - as - 1 - i)) hpre hcom hs
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hr.get (r := 5) (v := ptr m + w (32 * (as + i) + 15)) (by simp [gR_cT1]))
    (by rw [show as + (mid - as - 1 - i) = mid - 1 - i by omega]
        exact hr.get (r := 6) (v := ptr m + w (32 * (mid - 1 - i) + 16)) (by simp [gR_cT1]))
    hm' hso rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
  have hit := items_rev hi hst.2.1
  have hk := SlotsAre.keep hst.2.2 (by kdec) hsl
  have t48 := hk.get (off := 0x48) (v := w mid) (by simp [gS_cT1])
  have t50 := hk.get (off := 0x50) (v := w as) (by simp [gS_cT1])
  have t30 := hk.get (off := 0x30) (v := w ae) (by simp [gS_cT1])
  have hQ := And.intro hQ (sl_of hst.1 t50)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.keep hst.2.2 (by kdec)⟩, G, as, ae, mid, ?_, hM, by slots_tac⟩
    unfold R3; rw [← Rotate.revAt_full, show (mid - as) / 2 = i + 1 by omega]; exact hit
  · bud

/-! ## After the rotation -/

theorem R10916.leaf_844_0 : LeafGoal R10916.plan R10916.plan.cuts[12]! (R10916.plan.leaves addr% R10916 + 0x844)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cJ])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cJ])
  have hI := And.intro (init_F (c := cfg) h2 s48)
    (init_F (c := cfg) h2 (hb.get (off := 8) (v := w (bE m)) (by simp [gS_common])))
  have hQ := sl_of hcom s50
  conds_tac
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, R3 G as ae mid, items_keep hs hst.2,
      round_done (join_of_mid hM).1 (.inr (by omega))⟩
  · bud

theorem R10916.leaf_844_1 : LeafGoal R10916.plan R10916.plan.cuts[12]! (R10916.plan.leaves addr% R10916 + 0x844)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cJ])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cJ])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cJ])
  have hI := And.intro (init_F (c := cfg) h2 s48) (And.intro (init_F (c := cfg) h2 s50)
    (And.intro (init_F (c := cfg) h2 s30)
      (init_F (c := cfg) h2 (hb.get (off := 8) (v := w (bE m)) (by simp [gS_common])))))
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval] at hc
  simp (disch := decide) only [Sym.eval_bin, BinOp.eval, hI] at hc
  rw [show w mid - w ae + w as = w (mid - ae + as) by wgoal, ult_w (by omega) (by omega)] at hc
  simp at hc; omega

theorem R10916.leaf_844_3 : LeafGoal R10916.plan R10916.plan.cuts[12]! (R10916.plan.leaves addr% R10916 + 0x844)[3]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, mid, hs, hM, hsl⟩ hc
  have hr : RegsAre mh [] := trivial
  obtain ⟨⟨r1, r2, r3, -⟩, has, f1, f2, -, -⟩ := id hM
  lprep
  have s48 := hsl.get (off := 0x48) (v := w mid) (by simp [gS_cJ])
  have s50 := hsl.get (off := 0x50) (v := w as) (by simp [gS_cJ])
  have s30 := hsl.get (off := 0x30) (v := w ae) (by simp [gS_cJ])
  have hI := And.intro (init_F (c := cfg) h2 s48) (And.intro (init_F (c := cfg) h2 s50)
    (And.intro (init_F (c := cfg) h2 s30)
    (And.intro (init_F (c := cfg) h2 (hb.get (off := 8) (v := w (bE m)) (by simp [gS_common])))
      (init_F (c := cfg) h2 (hb.get (off := 0x10) (v := ptr m) (by simp [gS_common]))))))
  have hQ := sl_of hcom s50
  conds_tac
  have hKN := Nat.mul_le_mul_left K (show mid - (mid - ae + as) ≤ bE m - aS m by omega)
  have hq := Qf_le (be := bE m) (R := Rb m) (show as ≤ mid - ae + as by omega)
  simp only [Rb, ROT, LST, N] at hq
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roF hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have t48 := s48.keep fun _ _ => hst.2 _
  have t50 := s50.keep fun _ _ => hst.2 _
  have t30 := s30.keep fun _ _ => hst.2 _
  have hA : AsL m' (mid - ae + as) := by
    unfold AsL; rw [sl_of hst.1 t48, sl_of hst.1 t30, sl_of hst.1 t50]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hQ := And.intro hQ (show sl m' 0x48 - sl m' 0x30 + sl m' 0x50 = mid - ae + as from hA)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, R3 G as ae mid, mid - ae + as, mid, items_keep hs hst.2,
      by rw [show mid - ae + as = as + (mid - ae) by omega]; exact join_of_mid hM, by omega, hA,
      by slots_tac, by regs_tac⟩
  · bud

/-! ## `binaryLast`: the value, the head -/

theorem R10916.leaf_874_0 : LeafGoal R10916.plan R10916.plan.cuts[13]! (R10916.plan.leaves addr% R10916 + 0x874)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, hs, hJ, hlt, hA, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  lprep
  have h13 := hr.get (r := 13) (v := ptr m + w (32 * as)) (by simp [gR_cLv])
  have hI := And.intro (iP h13 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h13 hs (off := 8) (by omega) (by omega)) (And.intro (iP h13 hs (off := 16) (by omega)
      (by omega)) (iP h13 hs (off := 24) (by omega) (by omega))))
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, as, ae - as, items_keep hs hst.2,
      ⟨hJ, hlt, last_init (by omega)⟩, by omega, hA.same hcom hst.1 hst.2, hsl.same hst.2,
      by regs_tac⟩
  · bud

theorem R10916.leaf_8ac_0 : LeafGoal R10916.plan R10916.plan.cuts[14]! (R10916.plan.leaves addr% R10916 + 0x8ac)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  lprep
  have hk := Kstep size hsz
  have hK : K = 40 := rfl
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, by regs_tac⟩
  · bud

/-! ## `binaryLast`: the probe and the limb comparison -/

set_option hygiene false in
/-- The `binaryLast` probe's preparation: `t1`'s element loads, the size step, the slot facts. -/
macro "lpprep" : tactic => `(tactic| (
  obtain ⟨hJ, hlt, hl⟩ := id hLS
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  lprep
  have h6 := hr.get (r := 6) (v := ptr m + w (32 * (curr + size / 2))) (by simp [gR_cLp])
  have hI := And.intro (iP h6 hs (off := 0) (by omega) (by omega)) (And.intro
    (iP h6 hs (off := 8) (by omega) (by omega)) (And.intro (iP h6 hs (off := 16) (by omega)
      (by omega)) (iP h6 hs (off := 24) (by omega) (by omega))))
  pconds_tac
  have hk := Kstep size hsz
  have hK : K = 40 := rfl))

theorem R10916.leaf_8c0_0 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_8c0_1 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_8c0_2 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[2]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_8c0_3 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[3]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_8c0_4 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[4]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  exact absurd hc.2.2.2 hc.1

theorem R10916.leaf_8c0_5 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[5]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

theorem R10916.leaf_8c0_6 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[6]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  exact absurd hc.2.2.2 hc.1

theorem R10916.leaf_8c0_7 : LeafGoal R10916.plan R10916.plan.cuts[15]! (R10916.plan.leaves addr% R10916 + 0x8c0)[7]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, hLS, hsz, hA, hsl, hr⟩ hc
  lpprep
  refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := step_roP (extra := []) hpre hcom hm' hso rfl rfl rfl rfl (by decide)
  have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
    (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50))
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size, items_keep hs hst.2, hLS, hsz,
      hA.same hcom hst.1 hst.2, hsl.same hst.2, ?_⟩
    regs_cmp
  · bud

/-! ## `binaryLast`: the latch, and the round's end -/

theorem R10916.leaf_890_2 : LeafGoal R10916.plan R10916.plan.cuts[16]! (R10916.plan.leaves addr% R10916 + 0x890)[2]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, ⟨hJ, hlt, hl⟩, hsz, hA, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  simp only [cfg_key] at hl'
  cases hlv : ltBy u256Key (el G as) (el G (curr + size / 2)) <;>
    simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' <;> lprep <;>
    simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hR <;> conds_tac <;>
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩ <;> dsimp only at hm' he hso <;>
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide) <;>
    have hQ := And.intro (sl_same hcom hst.1 hst.2 0x48)
      (And.intro (sl_same hcom hst.1 hst.2 0x30) (sl_same hcom hst.1 hst.2 0x50)) <;>
    simp only [ExitOk] at he <;> exit_intro <;> dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr + size % 2 + size / 2, size / 2,
      items_keep hs hst.2, ⟨hJ, hlt, hl'⟩, by omega, hA.same hcom hst.1 hst.2, hsl.same hst.2,
      by regs_tac⟩
  · bud
  · exact he
  · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, as, ae, curr, size / 2, items_keep hs hst.2,
      ⟨hJ, hlt, hl'⟩, by omega, hA.same hcom hst.1 hst.2, hsl.same hst.2, by regs_tac⟩
  · bud

theorem R10916.leaf_890_0 : LeafGoal R10916.plan R10916.plan.cuts[16]! (R10916.plan.leaves addr% R10916 + 0x890)[0]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, ⟨hJ, hlt, hl⟩, hsz, hA, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  simp only [cfg_key] at hl'
  cases hlv : ltBy u256Key (el G as) (el G (curr + size / 2)) <;>
    simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' <;> lprep <;>
    simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hR <;> conds_tac <;>
    rw [show size / 2 = 0 by omega] at hl' <;>
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩ <;> dsimp only at hm' he hso <;>
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide) <;>
    simp only [ExitOk] at he <;> exit_intro <;> dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, G, items_keep hs hst.2,
      round_done (round_of_last hJ hl' hlt) (.inl (by omega))⟩
  · bud
  · exact he
  · exact ⟨hpre, he, hst.1, G, items_keep hs hst.2,
      round_done (round_of_last hJ hl' hlt) (.inl (by omega))⟩
  · bud

set_option maxHeartbeats 400000 in
theorem R10916.leaf_890_1 : LeafGoal R10916.plan R10916.plan.cuts[16]! (R10916.plan.leaves addr% R10916 + 0x890)[1]! := by
  leaf_intro
  rintro m mh ⟨⟨hpre, hpc, hcom, hb⟩, G, as, ae, curr, size, hs, ⟨hJ, hlt, hl⟩, hsz, hA, hsl, hr⟩ hc
  obtain ⟨⟨r1, r2, r3, -⟩, has, -⟩ := id hJ
  obtain ⟨l1, l2, -, -⟩ := id hl
  have hl' := last_step (round_sortedA hJ.1) hl hsz
  simp only [cfg_key] at hl'
  have hQ : sl mh 0x48 - sl mh 0x30 + sl mh 0x50 = as := hA
  cases hlv : ltBy u256Key (el G as) (el G (curr + size / 2)) <;>
    simp only [hlv, Bool.false_eq_true, if_false, if_true] at hl' <;> lprep <;>
    simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hR <;> conds_tac <;>
    rw [show size / 2 = 0 by omega] at hl'
  · have hc1 := last_curr (c := cfg) (m := m) hl' has
    have hQ : sl mh 0x48 - sl mh 0x30 + sl mh 0x50 = as := hA
    have h0 : size / 2 = 0 := by omega
    simp only [h0] at hR
    have hq := Qf_step (be := bE m) (R := Rb m) (as := as) (as' := 0 + size + curr) (by omega) (by omega)
    have hq' := Qf_step (be := bE m) (R := Rb m) hc1 (show curr + size % 2 + 0 < bE m by omega)
    have hK0 : K * 0 = 0 := Nat.mul_zero K
    simp only [Rb, ROT, LST, N] at hq hq'
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
    simp only [ExitOk] at he
    exit_intro
    all_goals dsimp only
    · exact he
    · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, curr + size % 2 + 0, ae, items_keep hs hst.2,
        round_of_last hJ hl' hlt, by omega, by regs_tac⟩
    · bud
  · have hc1 := last_curr (c := cfg) (m := m) hl' has
    have hQ : sl mh 0x48 - sl mh 0x30 + sl mh 0x50 = as := hA
    have h0 : size / 2 = 0 := by omega
    simp only [h0] at hR
    have hq := Qf_step (be := bE m) (R := Rb m) (as := as) (as' := 0 + curr) (by omega) (by omega)
    have hq' := Qf_step (be := bE m) (R := Rb m) hc1 (show curr < bE m by omega)
    have hK0 : K * 0 = 0 := Nat.mul_zero K
    simp only [Rb, ROT, LST, N] at hq hq'
    refine ⟨by simp, by bud, fun m' hm' he hso => ?_⟩
    dsimp only at hm' he hso
    have hst := step_none hpre hcom (fun a => nw_N) hm' (entryEnv_vars_lt _ _) hso (by decide)
    simp only [ExitOk] at he
    exit_intro
    all_goals dsimp only
    · exact he
    · exact ⟨⟨hpre, he, hst.1, hb.same hst.2⟩, G, curr, ae, items_keep hs hst.2,
        round_of_last hJ hl' hlt, by omega, by regs_tac⟩
    · bud

/-! ## Entry (`R10916+0x0`): `A` empty, `B` empty, the first round -/

theorem R10916.leaf_0_0 : LeafGoal R10916.plan R10916.plan.cuts[0]! (R10916.plan.leaves addr% R10916)[0]! := by
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, SBool.eval, env0_aS, env0_aE,
    beq_iff_eq] at hc
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl (by decide)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, items mh (ptr mh), hst.2,
      round_done (round_init hpre) (.inl (w_inj (u64_lt _ _) (u64_lt _ _) hc).symm)⟩
  · simp [bound]

theorem R10916.leaf_0_1 : LeafGoal R10916.plan R10916.plan.cuts[0]! (R10916.plan.leaves addr% R10916)[1]! := by
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    env0_aS, env0_aE, env0_bS, env0_bE, beq_iff_eq] at hc
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step hpre hm' hso rfl rfl rfl rfl (by decide)
  have hbb := w_inj (u64_lt _ _) (u64_lt _ _) hc.2
  obtain ⟨-, hr2, -⟩ := pre_runs hpre
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨hpre, he, hst.1, items mh (ptr mh), hst.2, round_done (round_init hpre)
      (.inr (by simp only [bE, bS] at hbb hr2 ⊢; omega))⟩
  · simp [bound]

theorem R10916.leaf_0_2 : LeafGoal R10916.plan R10916.plan.cuts[0]! (R10916.plan.leaves addr% R10916)[2]! := by
  leaf_intro
  rintro m mh ⟨rfl, hpc, hpre⟩ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    env0_aS, env0_aE, env0_bS, env0_bE, bne_iff_ne, ne_eq] at hc
  obtain ⟨hr1, hr2, hr3⟩ := pre_runs hpre
  have hne : aS mh ≠ aE mh := fun h => hc.1 (congrArg w h).symm
  have has : aS mh < aE mh := by omega
  have hfit := pre_hfit hpre
  have hbe := pre_bE hpre
  have hram := pre_items hpre
  have hR : mh.reg 10 = ptr mh := rfl
  have hI := And.intro (env0_aS (c := cfg) (m := mh)) (And.intro (env0_aE (c := cfg) (m := mh))
    (And.intro (env0_bS (c := cfg) (m := mh)) (env0_bE (c := cfg) (m := mh))))
  have hl1 := u64_lt (m := mh) (mh.reg 11) 0
  have hl2 := u64_lt (m := mh) (mh.reg 11) 8
  have hl3 := u64_lt (m := mh) (mh.reg 12) 0
  have hl4 := u64_lt (m := mh) (mh.reg 12) 8
  simp only [Layout.ramLo, Layout.ramHi] at hram
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  have hst := entry_step_ex (ex := [⟨2, 8, 8, .init 1 8 8⟩, ⟨2, 16, 8, .var 10⟩,
    ⟨2, 24, 8, .bin .add (.var 10) (.lit 18446744073709551600)⟩, ⟨2, 32, 8, .bin .add (.var 10) (.lit 15)⟩])
    hpre hm' hso rfl (by decide) rfl rfl rfl (by decide)
  have hb2 : (env0 cfg mh).base 2 = f mh := by simp [env0, entryEnv, Env.base, frame]
  have hsz : ∀ off, off + 8 ≤ 0x110 → off + 8 ≤ (env0 cfg mh).size 2 := fun off h => by
    simp [env0, entryEnv, Env.size, cfg_fs]; omega
  have h20 : FrameU64 m' (f mh) 0x20 (ptr mh + w 15) :=
    slot_at hm' (r := 2) (v := .bin .add (.var 10) (.lit 15)) (by decide) (hsz _ (by omega))
      (by decide) hb2 (by sevl <;> wgoal)
  have h18 : FrameU64 m' (f mh) 0x18 (ptr mh - w 16) :=
    slot_at hm' (r := 2) (v := .bin .add (.var 10) (.lit 18446744073709551600)) (by decide)
      (hsz _ (by omega)) (by decide) hb2 (by sevl <;> wgoal)
  have h10 : FrameU64 m' (f mh) 0x10 (ptr mh) :=
    slot_at hm' (r := 2) (v := .var 10) (by decide) (hsz _ (by omega)) (by decide) hb2 (by sevl)
  have h08 : FrameU64 m' (f mh) 8 (w (bE mh)) :=
    slot_at hm' (r := 2) (v := .init 1 8 8) (by decide) (hsz _ (by omega)) (by decide) hb2 (by sevl)
  have h30 : (m'.reg (Fin.ofNat 32 30)).toNat = aS mh := by
    rw [reg_at hm' 30]
    simp (disch := decide) only [SState.reg, List.getD_cons_succ, List.getD_cons_zero,
      Nat.reduceEqDiff, if_false, env0_aS, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (u64_lt _ _)
  simp only [ExitOk] at he
  exit_intro
  all_goals dsimp only
  · exact he
  · exact ⟨⟨hpre, he, hst.1, by slots_tac⟩, items mh (ptr mh), aS mh, aE mh, hst.2,
      round_init hpre, has, by regs_tac⟩
  · simp only [bOut, Q, ix, h30]
    have := entry_bound hpre
    omega

/-! The `sym_run` theorems under the names `zesu_assemble` takes (`F.run_<off>`), so the kernel
compares each run equation's arguments instead of re-evaluating every run in `F.reach_from`. -/
theorem R10916.run_0 : run zesuImage cutPcs 400 entry (S0 cfg) = some runE_leaves := runE
theorem R10916.run_7c : run zesuImage cutPcs 400 cOut (SF cfg) = some runOut_leaves := runOut
theorem R10916.run_94 : run zesuImage cutPcs 400 cFv (SP cfg 13 []) = some runFv_leaves := runFv
theorem R10916.run_cc : run zesuImage cutPcs 400 cF SN = some runF_leaves := runF
theorem R10916.run_e0 : run zesuImage cutPcs 400 cFp (SP cfg 6 []) = some runFp_leaves := runFp
theorem R10916.run_b0 : run zesuImage cutPcs 400 cFj SN = some runFj_leaves := runFj
theorem R10916.run_13c : run zesuImage cutPcs 400 cR0 (SF cfg) = some runR0_leaves := runR0
theorem R10916.run_188 : run zesuImage cutPcs 400 cR1 (SR3 cfg 7 28) = some runR1_leaves := runR1
theorem R10916.run_398 : run zesuImage cutPcs 400 cS0 (SF cfg) = some runS0_leaves := runS0
theorem R10916.run_3e8 : run zesuImage cutPcs 400 cS1 (SR3 cfg 28 29) = some runS1_leaves := runS1
theorem R10916.run_5f8 : run zesuImage cutPcs 400 cT0 (SF cfg) = some runT0_leaves := runT0
theorem R10916.run_62c : run zesuImage cutPcs 400 cT1 (SR3 cfg 5 6) = some runT1_leaves := runT1
theorem R10916.run_844 : run zesuImage cutPcs 400 cJ (SF cfg) = some runJ_leaves := runJ
theorem R10916.run_874 : run zesuImage cutPcs 400 cLv (SP cfg 13 []) = some runLv_leaves := runLv
theorem R10916.run_8ac : run zesuImage cutPcs 400 cL SN = some runL_leaves := runL
theorem R10916.run_8c0 : run zesuImage cutPcs 400 cLp (SP cfg 6 []) = some runLp_leaves := runLp
theorem R10916.run_890 : run zesuImage cutPcs 400 cLj SN = some runLj_leaves := runLj
theorem R10916.run_91c : run zesuImage cutPcs 400 cEp (SE cfg) = some runEp_leaves := runEp

zesu_assemble R10916

end ZesuExec.Fn.MergeInPlace.C10916
