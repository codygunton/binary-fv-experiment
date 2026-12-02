import ZesuExec.Fn.MergeInPlace.C9098.Vc
import ZesuExec.Fn.MergeInPlace.Words

/-!
# `sort.block.mergeInPlace__anon_9098`: leaf tactics, helpers and the cut lemmas
-/

namespace ZesuExec.Fn.MergeInPlace.C9098

set_option maxRecDepth 8000
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (revAt rev)

variable {img : Image}

theorem cfg_fs : cfg.fs = 240 := rfl
theorem cfg_key (m : Machine) : cfg.key m = AeLessThan.key := rfl
theorem ofInt_m12 : BitVec.ofInt 64 (-12) = w 18446744073709551604 := rfl

/-! ## Environments, as `simp` sees them -/

section
variable (mh : Machine) (r lo hi : Nat) (i : Nat)
theorem eN_v : (envN mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eF_v : (envF cfg mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eF_b0 : (envF cfg mh).base 0 = mh.reg 2 := rfl
theorem eP_v : (envP cfg r mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eP_b0 : (envP cfg r mh).base 0 = mh.reg 2 := rfl
theorem eP_b1 : (envP cfg r mh).base 1 = mh.reg (Fin.ofNat 32 r) := rfl
theorem eR_v : (envR cfg lo hi mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
theorem eR_b0 : (envR cfg lo hi mh).base 0 = mh.reg (Fin.ofNat 32 lo) - w 11 := rfl
theorem eR_b1 : (envR cfg lo hi mh).base 1 = mh.reg (Fin.ofNat 32 hi) - w 12 := rfl
theorem eR_b2 : (envR cfg lo hi mh).base 2 = mh.reg 2 := rfl
theorem e0_v : (env0 cfg mh).vars i = mh.reg (Fin.ofNat 32 i) := rfl
end

/-! ## The comparator's result in a register -/

theorem res_true : AeLessThan.res true = 1 := rfl
theorem res_false : AeLessThan.res false = 0 := rfl

/-- `binaryFirst`'s update: `-(r & 1) & d` is `d` when `r = 1`, `0` when `r = 0`. -/
theorem selF (b : Bool) (d : Word) :
    ((AeLessThan.res b <<< ((BitVec.ofNat 64 63).toNat % 64)).sshiftRight
      ((BitVec.ofNat 64 63).toNat % 64)) &&& d = if b then d else 0 := by
  rw [show (BitVec.ofNat 64 63).toNat % 64 = 63 from rfl]
  cases b
  · simp [AeLessThan.res]
  · simp only [AeLessThan.res, if_true]
    rw [show ((1 : Word) <<< 63).sshiftRight 63 = BitVec.allOnes 64 by decide]
    exact BitVec.allOnes_and

/-- `binaryLast`'s update: `((r & 1) - 1) & d` is `0` when `r = 1`, `d` when `r = 0`. -/
theorem selL (b : Bool) (d : Word) :
    ((AeLessThan.res b &&& BitVec.ofNat 64 1) - BitVec.ofNat 64 1) &&& d = if b then 0 else d := by
  cases b
  · simp only [AeLessThan.res, Bool.false_eq_true, if_false]
    rw [show ((0 : Word) &&& BitVec.ofNat 64 1) - BitVec.ofNat 64 1 = BitVec.allOnes 64 by decide]
    exact BitVec.allOnes_and
  · simp only [AeLessThan.res, if_true]
    rw [show ((1 : Word) &&& BitVec.ofNat 64 1) - BitVec.ofNat 64 1 = 0 by decide]
    simp

theorem selL' (b : Bool) (d : Word) :
    ((AeLessThan.res b &&& BitVec.ofNat 64 1) + BitVec.ofNat 64 18446744073709551615) &&& d =
      if b then 0 else d := by
  have e : (AeLessThan.res b &&& BitVec.ofNat 64 1) + BitVec.ofNat 64 18446744073709551615 =
      (AeLessThan.res b &&& BitVec.ofNat 64 1) - BitVec.ofNat 64 1 :=
    MergeInPlace.add_big (by decide) (by decide)
  rw [e]; exact selL b d

theorem wtoNat_zero : (0 : Word).toNat = 0 := rfl

/-! ## Leaf tactics -/

set_option hygiene false in
/-- A word equation or a `Nat` goal through `toNat` and `omega`. -/
macro "wgoal" : tactic => `(tactic| (
  try apply BitVec.eq_of_toNat_eq
  (simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod, BitVec.toNat_zero,
    wtoNat_zero, Nat.zero_add]) <;>
  (try simp (disch := omega) only [Nat.mod_eq_of_lt, MergeInPlace.wsub_mod]) <;> omega))

set_option hygiene false in
/-- A symbolic value under the cut's environment: registers by `hR`, loads by `hI`. -/
macro "sevl" : tactic => `(tactic| (
  simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eF_v, eF_b0, eP_v, eP_b0, eP_b1, eR_v, eR_b0, eR_b1, eR_b2, e0_v,
    hI, hR, Fin.reduceOfNat, Fin.isValue, ofInt_m12, MergeInPlace.add_big, MergeInPlace.mul_big,
    MergeInPlace.add_neg', Nat.reducePow, Nat.reduceSub, BitVec.ofInt_ofNat, ↓reduceIte,
    Bool.false_eq_true, selF, selL, selL', BitVec.zero_add]))

set_option hygiene false in
/-- `m'.reg r = v` from the leaf's symbolic value of `r`. -/
macro "rgoal" : tactic => `(tactic| (
  rw [reg_at hm' _]
  simp (disch := decide) only [SState.reg, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceEqDiff, if_false]
  sevl))

set_option hygiene false in
macro "regs_tac" : tactic => `(tactic| (
  simp only [eqO, eqL, List.cons_append, List.nil_append, RegsAre]
  and_intros <;> first | exact True.intro | (rgoal <;> wgoal)))

set_option hygiene false in
/-- The leaf's conditions as `Nat` facts. -/
macro "conds_tac" : tactic => `(tactic| (
  try simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, forall_eq_or_imp, SBool.eval,
    List.not_mem_nil, false_implies, implies_true, and_true] at hc
  try simp (disch := decide) only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, Sym.eval_ptr, BinOp.eval,
    eN_v, eF_v, eF_b0, eP_v, eP_b0, eP_b1, eR_v, eR_b0, eR_b1, eR_b2, e0_v,
    hI, hR, Fin.reduceOfNat, Fin.isValue, ofInt_m12, MergeInPlace.add_big, MergeInPlace.mul_big,
    MergeInPlace.add_neg', Nat.reducePow, Nat.reduceSub, BitVec.ofInt_ofNat,
    BitVec.ult, bne_iff_ne, beq_iff_eq, ne_eq, Bool.not_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_eq_true', selF, selL, selL', BitVec.zero_add, ↓reduceIte,
    Bool.false_eq_true] at hc
  try simp only [BitVec.toNat_eq] at hc
  try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod, BitVec.toNat_zero,
    wtoNat_zero] at hc
  try simp (disch := omega) only [Nat.mod_eq_of_lt, MergeInPlace.wsub_mod] at hc))

set_option hygiene false in
/-- A budget inequality: the budget definitions unfolded, the registers of the cut's machine
(`hR`), of the leaf's (`hm'`) and the slots (`hQ`) read off, then `omega`. -/
macro "bud" : tactic => `(tactic| (
  try dsimp only
  try simp only [bFv, bF, bFr, bR1, bS1, bJ0, bT1, bJ, bLv, bL, bLr, bound, ltC, AeLessThan.bound]
  try simp only [hQ]
  try simp only [Q, QL, ROT, LST, Rb, N, K, ix]
  try simp (disch := decide) only [MergeInPlace.reg_of_lt hm']
  try simp (disch := decide) only [SState.reg, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceEqDiff, if_false]
  try simp (disch := decide) only [Fin.reduceOfNat, Fin.isValue, hQ]
  try sevl
  try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    BitVec.toNat_and, Nat.and_one_is_mod, Nat.reducePow, Nat.reduceMod, BitVec.toNat_zero,
    wtoNat_zero]
  try simp (disch := omega) only [Nat.mod_eq_of_lt, MergeInPlace.wsub_mod]
  try simp (disch := omega) only [Nat.mod_eq_of_lt, MergeInPlace.wsub_mod] at hq
  try simp (disch := omega) only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left, Nat.mul_div_cancel]
  omega))

/-- A keep-list check over slot lists that mention the machine: the offsets are literal. -/
macro "kdec" : tactic => `(tactic| (
  try simp only [baseS, rotS, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true]
  decide))

set_option hygiene false in
/-- Name the facts every leaf uses: bounds, `sp`, the registers `hR`. -/
macro "lprep" : tactic => `(tactic| (
  have hfit := pre_hfit hpre
  have hbe := pre_bE hpre
  have hram := pre_items hpre
  have hfr := pre_frame hpre
  have h2 : mh.reg 2 = frame cfg m := hcom.2.1
  have h8 : mh.reg 8 = frame cfg m + w 240 := by
    rw [hcom.2.2.1]; exact (BitVec.sub_add_cancel _ _).symm
  have hR := And.intro h2 (And.intro h8 hr)
  simp only [RegsAre, eqO, eqL, List.cons_append, List.nil_append, Fin.reduceOfNat,
    and_true] at hR
  simp only [cfg_fs, Layout.ramLo, Layout.ramHi] at hram hfr
  have hI : True := trivial
  have hQ : True := trivial))

set_option hygiene false in
/-- A slot an `SF` leaf writes with the value `v` (registers `hR`, loads `hI`). -/
macro "slotF" v:term : tactic => `(tactic| exact slot_at hm' (r := 0) (v := $v) (by decide)
    (by simp [envF, entryEnv, Env.size, cfg_fs]) (by decide) (by rw [eF_b0, h2]) (by sevl <;> wgoal))

set_option hygiene false in
/-- A slot an `SR` leaf writes (region 2) with the value `v`. -/
macro "slotR" v:term : tactic => `(tactic| exact slot_at hm' (r := 2) (v := $v) (by decide)
    (by simp [envR, entryEnv, Env.size, cfg_fs]) (by decide) (by rw [eR_b2, h2]) (by sevl <;> wgoal))

/-! ## Exits

`exit_intro` proves the membership of the exit's cut in the plan's cut list by `decide`, which
refuses a goal with a free variable, and the plan here is over a variable image `img`.
`exit_at x img` (an exit at the pc of the cut `x img`) and `exit_call x img` (a call of the
comparator returning to it) do what `exit_intro` does, with the cut named and its membership
proved by `simp`; the cut's fields are unfolded as `exit_intro` leaves them. -/

/-- `exit_intro` for an exit at the pc of the cut `c img`. -/
macro "exit_at " c:ident img:term:max : tactic => `(tactic| (
  refine ExitGoal.at_cut (by rfl) ⟨$c $img, by simp [R9098.plan, vcPlan], ?_, ?_, ?_⟩
  all_goals dsimp only [$c:ident]))

/-- `exit_intro` for a call of the comparator returning to the cut `c img`. -/
macro "exit_call " c:ident img:term:max : tactic => `(tactic| (
  simp only [ExitGoal]
  refine ⟨_, ?x, rfl, ?_, ?_, fun m'' hpost =>
    ⟨$c $img, by simp [R9098.plan, vcPlan], rfl, ?_, ?_, ?_⟩⟩
  try (case x => exact ())
  all_goals dsimp only [$c:ident]))

/-! ## Helpers -/

theorem ult_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (w a).ult (w b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem w_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : w a = w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem Kstep (s : Nat) (h : 0 < s) : K * (s / 2) + K ≤ K * s := by
  have := Nat.mul_le_mul_left K (show s / 2 + 1 ≤ s by omega)
  rwa [Nat.mul_succ] at this

/-- All frame offsets but the copy at `d` (24 bytes). -/
def kBut (d : Nat) : List Nat := List.range d ++ List.range' (d + 24) (240 - (d + 24))

/-- All frame offsets but the given 8-byte slots. -/
def kSlots (sl : List Nat) : List Nat := (List.range 240).filter fun j => sl.all fun s => !(s ≤ j && j < s + 8)

theorem sl_same {m mh m' : Machine} (hc : Common cfg img m mh) (hc' : Common cfg img m m')
    (hall : ∀ a, m'.mem a = mh.mem a) (off : Nat) : sl m' off = sl mh off := by
  unfold sl u64; rw [hc'.2.1, hc.2.1]; simp only [hall]

theorem sl_of {m m' : Machine} {off : Nat} {v : Word} (hc : Common cfg img m m')
    (hv : FrameU64 m' (f m) off v) : sl m' off = v.toNat := by
  unfold sl; rw [hc.2.1]; exact u64_frame hv

/-- A register the comparator restores. -/
theorem ret_reg {m' m'' : Machine} (h : Returns m' m'') (r : Nat)
    (hr : Fin.ofNat 32 r ∈ calleeSaved := by decide) :
    m''.reg (Fin.ofNat 32 r) = m'.reg (Fin.ofNat 32 r) := h.2 _ hr

theorem frameU64_call {m mh m'' : Machine} (h : PreAt cfg img m)
    (hout : ∀ a, ¬ InRange (low cfg m) cs a → m''.mem a = mh.mem a) {off : Nat} {v : Word}
    (ho : off + 8 ≤ 240 := by decide) (hv : FrameU64 mh (f m) off v) : FrameU64 m'' (f m) off v :=
  hv.keep fun t _ => frame_call h hout (by simp only [cfg_fs]; omega)

theorem slots_call {m mh m'' : Machine} (h : PreAt cfg img m)
    (hout : ∀ a, ¬ InRange (low cfg m) cs a → m''.mem a = mh.mem a) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 240)) = true →
      SlotsAre mh (f m) L → SlotsAre m'' (f m) L
  | [], _, _ => trivial
  | (o, v) :: L, hin, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact ⟨frameU64_call h hout hin.1 h1, slots_call h hout hin.2 h2⟩

theorem copy_call {m mh m'' : Machine} (h : PreAt cfg img m)
    (hout : ∀ a, ¬ InRange (low cfg m) cs a → m''.mem a = mh.mem a) {d : Nat} {G : Nat → Nat → Byte}
    {e : Nat} (hd : d + 24 ≤ 240) (hc : CopyAt mh (f m) d G e) : CopyAt m'' (f m) d G e :=
  fun j hj => by rw [frame_call h hout (by simp only [cfg_fs]; omega)]; exact hc j hj

theorem sl_call {m mh m'' : Machine} (h : PreAt cfg img m) (hc : Common cfg img m mh)
    (hc'' : Common cfg img m m'')
    (hout : ∀ a, ¬ InRange (low cfg m) cs a → m''.mem a = mh.mem a) {off : Nat} (ho : off + 8 ≤ 240) :
    sl m'' off = sl mh off := by
  unfold sl u64; rw [hc''.2.1, hc.2.1]
  congr 2
  apply byteList_congr; intro t ht
  rw [frame_call h hout (by simp only [cfg_fs]; omega)]

theorem copy_keep {m mh m' : Machine} {d : Nat} {G : Nat → Nat → Byte} {e : Nat}
    (hall : ∀ a, m'.mem a = mh.mem a) (hc : CopyAt mh (f m) d G e) : CopyAt m' (f m) d G e :=
  fun j hj => by rw [hall]; exact hc j hj

theorem copy_keepL {m mh m' : Machine} {d : Nat} {G : Nat → Nat → Byte} {e : Nat} {keep : List Nat}
    (hk : ∀ j ∈ keep, m'.mem (f m + w j) = mh.mem (f m + w j))
    (hin : ((List.range 24).all fun j => keep.contains (d + j)) = true)
    (hc : CopyAt mh (f m) d G e) : CopyAt m' (f m) d G e :=
  fun j hj => by
    rw [hk _ (by have := List.all_eq_true.mp hin j (List.mem_range.mpr hj); simpa using this)]
    exact hc j hj

theorem RegsAre.app {mh : Machine} : ∀ {L L' : List (Nat × Word)}, RegsAre mh L → RegsAre mh L' →
    RegsAre mh (L ++ L')
  | [], _, _, h' => h'
  | (_, _) :: _, _, ⟨h1, h2⟩, h' => ⟨h1, RegsAre.app h2 h'⟩

theorem regs_ret {m' m'' : Machine} (hret : Returns m' m'') :
    ∀ {L : List (Nat × Word)}, (L.all fun p => decide (Fin.ofNat 32 p.1 ∈ calleeSaved)) = true →
      RegsAre m' L → RegsAre m'' L
  | [], _, _ => trivial
  | (_, _) :: _, hin, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact ⟨by rw [hret.2 _ hin.1]; exact h1, regs_ret hret hin.2 h2⟩

/-- After `binaryFirst`'s call: the comparator's result on the probe and the copy at `0x58`. -/
theorem ret_F {m m' m'' : Machine} {G : Nat → Nat → Byte} {as ae curr size : Nat}
    (hpre : PreAt cfg img m) (hc' : Common cfg img m m') (hb : SlotsAre m' (f m) (baseS m))
    (hs' : Items m m' G)
    (hFS : FirstS m G as ae curr size) (hsz : 0 < size) (hsl : SlotsAre m' (f m) [(0x50, w (24 * as))])
    (hcp : CopyAt m' (f m) 0x58 G as)
    (hr : RegsAre m' (eqO m as ae ++ [(22, w curr), (25, w size), (26, w (size / 2))]))
    (h10 : m'.reg 10 = ptr m + w (24 * (curr + size / 2))) (h11 : m'.reg 11 = frame cfg m + w 0x58)
    (h1 : m'.reg 1 = w addr% R9098 + 0xec)
    (hpost : AeLessThan.Post m' m'' ∧ Fn.Preserved m' m'') :
    aFr img m m'' ∧ m''.reg 21 = w as ∧ m''.reg 26 = w (size / 2) := by
  obtain ⟨hc'', hout⟩ := common_call hpre hc' (by simp [cfg]) hpost
  have hf2 := hFS.2.2.2.1
  have hpc : m''.pc.toNat = cFr := by rw [hpost.1.1.1, h1]; decide
  have h10'' : m''.reg (Fin.ofNat 32 10) =
      AeLessThan.res (ltBy (cfg.key m) (el G (curr + size / 2)) (el G as)) := by
    rw [show m''.reg (Fin.ofNat 32 10) = m''.reg 10 from rfl, hpost.1.2.2, h10, h11,
      keyAt_items hs' (by omega), keyAt_copy (f := frame cfg m) hcp]; rfl
  have hr'' := regs_ret hpost.1.1 (by simp [eqO, calleeSaved]) hr
  refine ⟨⟨⟨hpre, hpc, hc'', slots_call hpre hout (by simp [baseS]) hb⟩, G, as, ae, curr, size,
    items_call hpre hs' hout, hFS, hsz, slots_call hpre hout (by simp) hsl, copy_call hpre hout
    (by decide) hcp, ?_⟩, ?_, ?_⟩
  · have := RegsAre.app hr'' (show RegsAre m'' [(10, AeLessThan.res (ltBy (cfg.key m)
      (el G (curr + size / 2)) (el G as)))] from ⟨h10'', trivial⟩)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  · exact hr''.get (r := 21) (by simp [eqO])
  · exact hr''.get (r := 26) (by simp [eqO])

/-- After `binaryLast`'s call: the comparator's result on the copy at `0x70` and the probe. -/
theorem ret_L {m m' m'' : Machine} {G : Nat → Nat → Byte} {as ae curr size : Nat}
    (hpre : PreAt cfg img m) (hc' : Common cfg img m m') (hb : SlotsAre m' (f m) (baseS m))
    (hs' : Items m m' G)
    (hLS : LastS m G as ae curr size) (hsz : 0 < size) (hA : AsL m' as)
    (hcp : CopyAt m' (f m) 0x70 G as)
    (hr : RegsAre m' (eqL m ae ++ [(21, w curr), (23, w size), (9, w (size / 2))]))
    (h10 : m'.reg 10 = frame cfg m + w 0x70) (h11 : m'.reg 11 = ptr m + w (24 * (curr + size / 2)))
    (h1 : m'.reg 1 = w addr% R9098 + 0x66c)
    (hpost : AeLessThan.Post m' m'' ∧ Fn.Preserved m' m'') :
    aLr img m m'' ∧ AsL m'' as ∧ m''.reg 9 = w (size / 2) ∧ sl m'' 0x50 = sl m' 0x50 ∧
      sl m'' 0x28 = sl m' 0x28 ∧ ix m'' 22 = ix m' 22 := by
  obtain ⟨hc'', hout⟩ := common_call hpre hc' (by simp [cfg]) hpost
  have hl2 := hLS.2.2.2.1
  have hlt := hLS.2.1
  have hpc : m''.pc.toNat = cLr := by rw [hpost.1.1.1, h1]; decide
  have h10'' : m''.reg (Fin.ofNat 32 10) =
      AeLessThan.res (ltBy (cfg.key m) (el G as) (el G (curr + size / 2))) := by
    rw [show m''.reg (Fin.ofNat 32 10) = m''.reg 10 from rfl, hpost.1.2.2, h10, h11,
      keyAt_items hs' (by omega), keyAt_copy (f := frame cfg m) hcp]; rfl
  have hr'' := regs_ret hpost.1.1 (by simp [eqL, calleeSaved]) hr
  have e50 := sl_call hpre hc' hc'' hout (off := 0x50) (by decide)
  have e28 := sl_call hpre hc' hc'' hout (off := 0x28) (by decide)
  have e22 : ix m'' 22 = ix m' 22 := by unfold ix; rw [ret_reg hpost.1.1 22]
  have hA'' : AsL m'' as := by unfold AsL at hA ⊢; rw [e50, e28, e22]; exact hA
  refine ⟨⟨⟨hpre, hpc, hc'', slots_call hpre hout (by simp [baseS]) hb⟩, G, as, ae, curr, size,
    items_call hpre hs' hout, hLS, hsz, hA'', copy_call hpre hout (by decide) hcp, ?_⟩, hA'',
    hr''.get (r := 9) (by simp [eqL]), e50, e28, e22⟩
  have := RegsAre.app hr'' (show RegsAre m'' [(10, AeLessThan.res (ltBy (cfg.key m)
    (el G as) (el G (curr + size / 2))))] from ⟨h10'', trivial⟩)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

theorem QL_eq {m mh m' : Machine} (h50 : sl m' 0x50 = sl mh 0x50) (h28 : sl m' 0x28 = sl mh 0x28)
    (h22 : ix m' 22 = ix mh 22) : QL m m' = QL m mh := by
  unfold QL; rw [h50, h28, h22]

theorem AsL_eq {mh m' : Machine} {as : Nat} (h50 : sl m' 0x50 = sl mh 0x50)
    (h28 : sl m' 0x28 = sl mh 0x28) (h22 : ix m' 22 = ix mh 22) (h : AsL mh as) : AsL m' as := by
  unfold AsL at *; rw [h50, h28, h22]; exact h

theorem ix_keep {mh m' : Machine} {r : Nat} (h : m'.reg (Fin.ofNat 32 r) = mh.reg (Fin.ofNat 32 r)) :
    ix m' r = ix mh r := by unfold ix; rw [h]

theorem sl_keep {m mh m' : Machine} {keep : List Nat} (hc : Common cfg img m mh)
    (hc' : Common cfg img m m')
    (hk : ∀ j ∈ keep, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) {off : Nat}
    (hin : ((List.range 8).all fun t => keep.contains (off + t)) = true) : sl m' off = sl mh off := by
  unfold sl u64; rw [hc'.2.1, hc.2.1]
  congr 2
  apply byteList_congr; intro t ht
  rw [hk _ (by have := List.all_eq_true.mp hin t (List.mem_range.mpr ht); simpa using this)]

theorem Q_of {m m' : Machine} {a : Nat} (h : m'.reg (Fin.ofNat 32 21) = w a) (ha : a < 2 ^ 64) :
    Q m m' = Qf (bE m) a (Rb m) := by
  unfold Q ix; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem QL_of {m mh : Machine} {as : Nat} (h : AsL mh as) : QL m mh = Qf (bE m) as (Rb m) := by
  unfold QL; unfold AsL at h; rw [h]

theorem last_zero {key : List Byte → List Byte} {G : Nat → Nat → Byte} {v : List Byte}
    {lo hi c s : Nat} (h : Last key G v lo hi c s) (hs : s = 0) : Last key G v lo hi c 0 := hs ▸ h

theorem first_zero {key : List Byte → List Byte} {G : Nat → Nat → Byte} {v : List Byte}
    {lo hi c s : Nat} (h : First key G v lo hi c s) (hs : s = 0) : First key G v lo hi c 0 := hs ▸ h

/-! ## Cut points -/

theorem R9098.cut_0 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[0]! := by
  intro img; cut_intro; rintro m mh ⟨rfl, hpc, hpre, -⟩
  exact ⟨(cut0_facts hpre).1, (cut0_facts hpre).2, hpre.1, hpc⟩

theorem R9098.cut_bc : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[2]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩; exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩
theorem R9098.cut_63c : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[10]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨-, hpc, hcom, -⟩, -⟩; exact ⟨cutN_facts.1, cutN_facts.2, hcom.1, hpc⟩

theorem R9098.cut_ec : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[3]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩
theorem R9098.cut_460 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[6]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩
theorem R9098.cut_5ec : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[8]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩
theorem R9098.cut_66c : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[11]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, -⟩
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem R9098.cut_94 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[1]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, hs, ⟨-, -, h3, -⟩, has, hae, -, hr⟩
  have h := cutP_facts hpre hcom hs (show as < bE m by omega)
    (hr.get (r := 11) (v := ptr m + w (24 * as)) (by simp [eqO]))
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R9098.cut_614 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[9]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, hs, ⟨⟨-, has, -⟩, hlt, -⟩, hae, -, hr⟩
  have h := cutP_facts hpre hcom hs (show as < bE m by omega)
    (hr.get (r := 12) (v := ptr m + w (24 * as)) (by simp [eqL]))
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R9098.cut_164 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[4]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, mid, i, hs, ⟨⟨-, -, h3, -⟩, -⟩, hi, -, hr⟩
  have h := cutR_facts hpre hcom hs (e₁ := as + i) (e₂ := ae - 1 - i) (by omega) (by omega) (by omega)
    (hr.get (r := 13) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (hr.get (r := 14) (v := ptr m + w (24 * (ae - 1 - i) + 12)) (by simp))
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R9098.cut_314 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[5]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, mid, i, hs, ⟨-, -, hf⟩, hi, -, hr⟩
  have := hf.2.1
  have h := cutR_facts hpre hcom hs (e₁ := ae + i) (e₂ := mid - 1 - i) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (ae + i) + 11)) (by simp))
    (hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R9098.cut_4a0 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[7]! := by
  intro img
  cut_intro; rintro m mh ⟨⟨hpre, hpc, hcom, -⟩, G, as, ae, mid, i, hs, ⟨-, -, hf⟩, hi, -, hr⟩
  have := hf.2.1
  have h := cutR_facts hpre hcom hs (e₁ := as + i) (e₂ := mid - 1 - i) (by omega) (by omega) (by omega)
    (hr.get (r := 10) (v := ptr m + w (24 * (as + i) + 11)) (by simp))
    (hr.get (r := 11) (v := ptr m + w (24 * (mid - 1 - i) + 12)) (by simp))
  exact ⟨h.1, h.2, hcom.1, hpc⟩

theorem R9098.cut_690 : ∀ img : Image, CutOK (R9098.plan img) (R9098.plan img).cuts[12]! := by
  intro img
  cut_intro; rintro m mh ⟨hpre, hpc, hcom, -⟩
  exact ⟨(cutE_facts hpre hcom).1, (cutE_facts hpre hcom).2, hcom.1, hpc⟩

end ZesuExec.Fn.MergeInPlace.C9098
