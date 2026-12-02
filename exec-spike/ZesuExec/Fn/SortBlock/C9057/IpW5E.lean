import ZesuExec.Fn.SortBlock.C9057.IpW5D

/-!
# `sort.block.block__anon_9057`: the insertion sort's comparator return (S33 wave 2, W5; plan 374)

`B9057+0x781c` in `SIs` (region 0: the 48 bytes of elements `bs+j-1`, `bs+j` at `s3`): not less →
the outer loop's next element (`insAt_next`; `B9057+0x7804`, or `ins_done` and the `pull` loop
`B9057+0x7924` when `i + 1 = n`); less → the two elements exchanged inline (`W5.isCore` with the
write list's byte sources checked by `decide`, `W5.is_swap`) and `insIn_swap`: the next inner step
`B9057+0x780c`, or with `j - 1 = 0` the outer loop's next element as before.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR sS sR w_ult w_add)

set_option maxRecDepth 8000

namespace W5

section
variable {m mh m' : Machine} {ss : SState}

/-- Two offsets of one base. -/
theorem pw_eq (p : Word) {a b : Nat} (h : a = b) : p + w a = p + BitVec.ofNat 64 b := by subst h; rfl

/-- The 48 bytes at `ip m x` (elements `x`, `x+1`) read through the items. -/
theorem ip48 {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) {x k : Nat}
    (hx : x + 1 < len m) (hk : k < 48) : mh.mem (ip m x + w k) = some (G (x + k / 24) (k % 24)) := by
  have h1 : x + k / 24 < len m := by omega
  have h2 : k % 24 < cfg.E := by rw [cfgE]; omega
  have := hI (x + k / 24) h1 (k % 24) h2
  rw [← this, ip, add_w_add]; refine congrArg mh.mem (pw_eq _ ?_); rw [cfgE]; omega

theorem ip_range48 (h : Pre cfg m) {x e o : Nat} (hx : x + 1 < len m) (he : e < len m) (ho : o < 24)
    (hr : InRange (ip m x) 48 (ptr m + w (cfg.E * e + o))) : e = x ∨ e = x + 1 := by
  have a := itemN h he (j := o) (by simp only [cfgE]; omega)
  have b := itemN0 h (show x < len m by omega)
  simp only [ip, cfgE] at a b hr ⊢
  unfold InRange at hr; rw [a, b] at hr; omega

theorem isCore {σ : Nat → Nat} (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (envIs m mh) ss m')
    (hso : SameOutside (InWritable (envIs m mh) SIs) mh m') (hlen : ss.regions.length = 2)
    (hsrc : ∀ j < 48, MergeInPlace.memSrc ss.mem 0 j = some (0, σ j))
    (hnf : (ss.mem.all fun x => x.r != 1) = true)
    (h2 : ss.reg 2 = .ptr 1 0) (h8 : ss.reg 8 = .ptr 1 13104)
    {x : Nat} (h19 : mh.reg 19 = ip m x) (hx : x + 1 < len m) :
    Common cfg m m' ∧ (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      (∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 48 a) ∧
      (∀ j < 48, m'.mem (ip m x + w j) = some ((mh.mem (ip m x + w (σ j))).getD 0)) := by
  have hb0 : (envIs m mh).base 0 = ip m x := by simp [envIs, entryEnv, Env.base, h19]
  have hb1 : (envIs m mh).base 1 = frame cfg m := by simp [envIs, entryEnv, Env.base]
  have hm0 : ∀ r j, (envIs m mh).byte0 r j = (mh.mem ((envIs m mh).base r + w j)).getD 0 :=
    fun _ _ => rfl
  have hnf' : ∀ x ∈ ss.mem, x.r ≠ 1 := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hnf; exact hnf
  have hw0 : ∀ j < 48, m'.mem (ip m x + w j) = some ((mh.mem (ip m x + w (σ j))).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envIs, entryEnv, Env.size]; omega) (hsrc j hj)
    rw [hb0, hm0, hb0] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 1 j (by omega) (by simp [envIs, entryEnv, Env.size]; omega)
    rw [hb1, memByte_none hnf', hm0, hb1] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h (show x < len m by omega)
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hfit
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 48 a := by
    intro a ha
    by_cases hW : InWritable (envIs m mh) SIs a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | _ | k
      · have hj' : j < 48 := by simpa using hj
        show InRange _ 48 (mh.reg 19 + w j); rw [h19]
        have := toNat_add_ofNat (b := ip m x) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · exact absurd (hfk j (by simpa using hj)) (by simpa using ha)
      · simp at hR
    · exact absurd (hso a hW) ha
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (ss.reg 2) = _; rw [h2]; simp [Sym.eval, hb1, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (ss.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb1]; unfold frame; exact ofInt_cancel _ _
  have hin : ∀ a, InRange (ip m x) 48 a → InRange (ptr m) (cfg.E * len m) a := by
    intro a hr; simp only [ip] at hr; unfold InRange at hr ⊢; simp only [cfgE]; omega
  exact ⟨common_frame h hc (fun a ha => .inr (hin a (hch a ha)))
    (fun j hj => by rw [hfk j hj]; exact el_frame h hc hj) hsp.1 hsp.2, hfk, hch, hw0⟩

theorem is_swap {G : Nat → Nat → Byte} (h : Pre cfg m) (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    {x : Nat} (hx : x + 1 < len m) (hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 48 a)
    (hw : ∀ j < 48, m'.mem (ip m x + w j) = some ((mh.mem (ip m x + w ((j + 24) % 48))).getD 0)) :
    SliceIs cfg.E (len m) (ptr m) m' (xchB x (x + 1) cfg.E G) := by
  intro e he o ho
  have ho' : o < 24 := by simp only [cfgE] at ho; exact ho
  unfold xchB
  rw [if_pos ho]
  by_cases ex : e = x
  · subst ex
    rw [if_pos rfl, show ptr m + BitVec.ofNat 64 (cfg.E * e + o) = ip m e + w o by
      rw [ip, add_w_add]; rfl, hw o (by omega), show (o + 24) % 48 = o + 24 by omega,
      ip48 hI hx (by omega), show (o + 24) / 24 = 1 by omega, show (o + 24) % 24 = o by omega]
    rfl
  by_cases ey : e = x + 1
  · subst ey
    rw [if_neg ex, if_pos rfl, show ptr m + BitVec.ofNat 64 (cfg.E * (x + 1) + o) = ip m x + w (24 + o) by
      rw [ip, add_w_add]; refine (pw_eq _ ?_).symm; rw [cfgE]; omega, hw (24 + o) (by omega),
      show (24 + o + 24) % 48 = o by omega, ip48 hI hx (by omega), show o / 24 = 0 by omega,
      show o % 24 = o by omega, Nat.add_zero]
    rfl
  rw [if_neg ex, if_neg ey]
  refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o ho)
  rcases ip_range48 h hx he ho' (hch _ hne) with h1 | h1
  · exact ex h1
  · exact ey h1

theorem is_keep {G : Nat → Nat → Byte} (h : Pre cfg m) (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    {x : Nat} (hx : x + 1 < len m) (hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 48 a)
    (hw : ∀ j < 48, m'.mem (ip m x + w j) = some ((mh.mem (ip m x + w j)).getD 0)) :
    SliceIs cfg.E (len m) (ptr m) m' G := by
  intro e he o ho
  have ho' : o < 24 := by simp only [cfgE] at ho; exact ho
  by_cases ex : e = x ∨ e = x + 1
  · have hk : ptr m + BitVec.ofNat 64 (cfg.E * e + o) = ip m x + w (24 * (e - x) + o) := by
      rw [ip, add_w_add]; refine (pw_eq _ ?_).symm; rw [cfgE]; omega
    rw [hk, hw _ (by omega), ip48 hI hx (by omega), show x + (24 * (e - x) + o) / 24 = e by omega,
      show (24 * (e - x) + o) % 24 = o by omega]
    rfl
  refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o ho)
  exact ex (ip_range48 h hx he ho' (hch _ hne))

end

theorem res_and1 (b : Bool) : (AeLessThan.res b &&& BitVec.ofNat 64 1 == BitVec.ofNat 64 0) = !b := by
  cases b <;> decide

/-- `-i - 1`. -/
theorem w_negS {a : Nat} (h1 : 1 ≤ a) (h : a < 2 ^ 62) :
    w (2 ^ 64 - a) + BitVec.ofNat 64 18446744073709551615 = w (2 ^ 64 - (a + 1)) := by
  have key : w (2 ^ 64 - (a + 1)) + w 1 = w (2 ^ 64 - a) := by rw [w_add]; congr 1; omega
  generalize w (2 ^ 64 - a) = x at key ⊢
  generalize w (2 ^ 64 - (a + 1)) = r at key ⊢
  rw [show w 1 = BitVec.ofNat 64 1 from rfl] at key
  bv_omega

theorem w_negP {b : Nat} (h1 : 2 ≤ b) (h : b < 2 ^ 62) :
    w (2 ^ 64 - b) + BitVec.ofNat 64 1 = w (2 ^ 64 - (b - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem w_negP0 {b : Nat} (h1 : 1 ≤ b) (h : b < 2 ^ 62) :
    (w (2 ^ 64 - b) + BitVec.ofNat 64 1 == BitVec.ofNat 64 0) = decide (b = 1) := by
  by_cases hb : b = 1
  · subst hb; decide
  · rw [decide_eq_false hb]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    simp only [w, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega

theorem w_inc_eq {a n : Nat} (ha : a < 2 ^ 62) (hn : n < 2 ^ 62) :
    (w a + BitVec.ofNat 64 1 == w n) = decide (a + 1 = n) := by
  rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  by_cases h : a + 1 = n
  · subst h; simp
  · rw [decide_eq_false h]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    simp only [w, BitVec.toNat_ofNat] at this
    omega

/-- `s3 - 24`. -/
theorem ip_back24 (m : Machine) (x : Nat) : ip m (x + 1) + BitVec.ofInt 64 (-24) = ip m x := by
  rw [ip, ip, show 24 * (x + 1) = 24 * x + 24 by omega, ← w_add, BitVec.add_assoc, BitVec.add_assoc,
    show w 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]

/-- `s1 + 24`. -/
theorem ip_fwd24 (m : Machine) (x : Nat) : ip m x + BitVec.ofNat 64 24 = ip m (x + 1) := by
  rw [ip, ip, BitVec.add_assoc, show 24 * (x + 1) = 24 * x + 24 by omega, ← w_add]

/-- The insertion sort done: the redistribution's base. -/
theorem ins_rd {m : Machine} {g D s : Nat} {Gc Gi : Nat → Nat → Byte} (hpre : Pre cfg m) (hlv : LvOk m g D)
    (hok : S5Ok m g D s) (hend : IpEnd9 m g D s Gc)
    (hi : InsAt cfg.E cfg.key Gc Gi (iB m D g s) (iF m D g s - iB m D g s) (iF m D g s - iB m D g s)) :
    RdB9 m g D s Gi := by
  obtain ⟨J, G1, hG1, hp, hJ, hJD⟩ := hend
  have hz := i2_sizes hpre hlv hok.1 hok.2
  exact ins_done (Nat.mod_lt _ hlv.1) hlv.2.2.2.2.1 (C10553.lv_two_le hlv).1 hG1 hp hJ hJD (by omega)
    (by simp only [lv, Nat.one_mul]; exact ipFind_le hok.2 hok.1) hi

end W5

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

set_option maxHeartbeats 400000 in
theorem B9057.leaf_781c_0 : LeafGoal B9057.plan B9057.plan.cuts[374]! (B9057.plan.leaves addr% B9057 + 0x781c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1, hres⟩ := hP
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v : ∀ i, (envIs m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have hres' : mh.reg (Fin.ofNat 32 10) = AeLessThan.res (ltR Gi (iB m D g s + b) (iB m D g s + b - 1)) := hres
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, hres'] at c1
  try simp only [W5.res_and1] at c1
  have hlt : ltR Gi (iB m D g s + b) (iB m D g s + b - 1) = false := by simpa using c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20, r18] at c2
  try simp only [bne] at c2
  rw [W5.w_inc_eq (by omega) (by omega)] at c2
  have han : a + 1 = iF m D g s - iB m D g s := by simpa using c2
  have hnext := insAt_next hins (.inr hlt)
  rw [han] at hnext
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hfk, hch, hw⟩ := W5.isCore (σ := fun j => j) hpre hcom hm' hso rfl (fun j _ => rfl) (by decide) rfl rfl
    r19 (show iB m D g s + b - 1 + 1 < len m by omega)
  have hsl' := slots_keepF hfk (by rfl) hsl
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; simp only [Sym.eval_var, v, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨_, W5.ins_rd hpre hlv hok hend hnext, W5.is_keep hpre hit (show iB m D g s + b - 1 + 1 < len m by omega) hch hw⟩, g27, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_781c_1 : LeafGoal B9057.plan B9057.plan.cuts[374]! (B9057.plan.leaves addr% B9057 + 0x781c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1, hres⟩ := hP
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v : ∀ i, (envIs m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have hres' : mh.reg (Fin.ofNat 32 10) = AeLessThan.res (ltR Gi (iB m D g s + b) (iB m D g s + b - 1)) := hres
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, hres'] at c1
  try simp only [W5.res_and1] at c1
  have hlt : ltR Gi (iB m D g s + b) (iB m D g s + b - 1) = false := by simpa using c1
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20, r18] at c2
  try simp only [bne] at c2
  rw [W5.w_inc_eq (by omega) (by omega)] at c2
  have han : a + 1 ≠ iF m D g s - iB m D g s := by simpa using c2
  have hnext := insAt_next hins (.inr hlt)
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hfk, hch, hw⟩ := W5.isCore (σ := fun j => j) hpre hcom hm' hso rfl (fun j _ => rfl) (by decide) rfl rfl
    r19 (show iB m D g s + b - 1 + 1 < len m by omega)
  have hsl' := slots_keepF hfk (by rfl) hsl
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (iB m D g s + (a + 1) - 1) := by
    rd hm' 9; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r9]
    rw [W5.ip_fwd24]; congr 1; omega
  have g18 : m'.reg (Fin.ofNat 32 18) = w (iF m D g s - iB m D g s) := by
    rd hm' 18; simp only [Sym.eval_var, v, r18]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (a + 1) := by
    rd hm' 20; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g21 : m'.reg (Fin.ofNat 32 21) = w (2 ^ 64 - (a + 1)) := by
    rd hm' 21; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r21]
    exact W5.w_negS (by omega) (by omega)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; simp only [Sym.eval_var, v, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a + 1, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨hs5, Gc, _, hend, hnext, W5.is_keep hpre hit (show iB m D g s + b - 1 + 1 < len m by omega) hch hw, by omega, by omega⟩, g9, g18, g20, g21, g27, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of g18 (by omega), rg9_of g20 (by omega),
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_781c_2 : LeafGoal B9057.plan B9057.plan.cuts[374]! (B9057.plan.leaves addr% B9057 + 0x781c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1, hres⟩ := hP
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v : ∀ i, (envIs m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have hres' : mh.reg (Fin.ofNat 32 10) = AeLessThan.res (ltR Gi (iB m D g s + b) (iB m D g s + b - 1)) := hres
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, hres'] at c1
  try simp only [W5.res_and1] at c1
  have hlt : ltR Gi (iB m D g s + b) (iB m D g s + b - 1) = true := by
    cases h : ltR Gi (iB m D g s + b) (iB m D g s + b - 1)
    · rw [h] at c1; exact absurd c1 (by decide)
    · rfl
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r22] at c2
  try simp only [bne] at c2
  rw [W5.w_negP0 hb1 (by omega)] at c2
  have hsw := insIn_swap hins (by omega) hlt
  rw [show iB m D g s + b = iB m D g s + b - 1 + 1 by omega] at hsw
  have hb2 : b ≠ 1 := by simpa using c2
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hfk, hch, hw⟩ := W5.isCore (σ := fun j => (j + 24) % 48) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    r19 (show iB m D g s + b - 1 + 1 < len m by omega)
  have hsl' := slots_keepF hfk (by rfl) hsl
  have g19 : m'.reg (Fin.ofNat 32 19) = ip m (iB m D g s + (b - 1) - 1) := by
    rd hm' 19
    simp only [Sym.eval_ptr, envIs, entryEnv, Env.base, List.getD_cons_zero]
    rw [show mh.reg 19 = ip m (iB m D g s + b - 1) from r19,
      show iB m D g s + b - 1 = iB m D g s + (b - 1) - 1 + 1 by omega]
    exact W5.ip_back24 _ _
  have g22 : m'.reg (Fin.ofNat 32 22) = w (2 ^ 64 - (b - 1)) := by
    rd hm' 22; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r22]
    exact W5.w_negP (by omega) (by omega)
  have k9 : m'.reg (Fin.ofNat 32 9) = _ := (ZesuExec.Fn.Rotate.reg_at hm' 9).trans r9
  have k18 : m'.reg (Fin.ofNat 32 18) = _ := (ZesuExec.Fn.Rotate.reg_at hm' 18).trans r18
  have k20 : m'.reg (Fin.ofNat 32 20) = _ := (ZesuExec.Fn.Rotate.reg_at hm' 20).trans r20
  have k21 : m'.reg (Fin.ofNat 32 21) = _ := (ZesuExec.Fn.Rotate.reg_at hm' 21).trans r21
  have k27 : m'.reg (Fin.ofNat 32 27) = _ := (ZesuExec.Fn.Rotate.reg_at hm' 27).trans r27
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b - 1, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨hs5, Gc, _, hend, hsw, W5.is_swap hpre hit (show iB m D g s + b - 1 + 1 < len m by omega) hch hw, by omega⟩, k9, k18, k20, k21, k27, g19, g22, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of k18 (by omega), rg9_of k20 (by omega), rgN9_of g22 (by omega) (by omega),
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_781c_3 : LeafGoal B9057.plan B9057.plan.cuts[374]! (B9057.plan.leaves addr% B9057 + 0x781c)[3]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1, hres⟩ := hP
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v : ∀ i, (envIs m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have hres' : mh.reg (Fin.ofNat 32 10) = AeLessThan.res (ltR Gi (iB m D g s + b) (iB m D g s + b - 1)) := hres
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, hres'] at c1
  try simp only [W5.res_and1] at c1
  have hlt : ltR Gi (iB m D g s + b) (iB m D g s + b - 1) = true := by
    cases h : ltR Gi (iB m D g s + b) (iB m D g s + b - 1)
    · rw [h] at c1; exact absurd c1 (by decide)
    · rfl
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r22] at c2
  try simp only [bne] at c2
  rw [W5.w_negP0 hb1 (by omega)] at c2
  have hsw := insIn_swap hins (by omega) hlt
  rw [show iB m D g s + b = iB m D g s + b - 1 + 1 by omega] at hsw
  have hb2 : b = 1 := by simpa using c2
  have hnext := insAt_next hsw (.inl (by omega))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20, r18] at c3
  try simp only [bne] at c3
  rw [W5.w_inc_eq (by omega) (by omega)] at c3
  have han : a + 1 = iF m D g s - iB m D g s := by simpa using c3
  rw [han] at hnext
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hfk, hch, hw⟩ := W5.isCore (σ := fun j => (j + 24) % 48) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    r19 (show iB m D g s + b - 1 + 1 < len m by omega)
  have hsl' := slots_keepF hfk (by rfl) hsl
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; simp only [Sym.eval_var, v, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨_, W5.ins_rd hpre hlv hok hend hnext, W5.is_swap hpre hit (show iB m D g s + b - 1 + 1 < len m by omega) hch hw⟩, g27, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_781c_4 : LeafGoal B9057.plan B9057.plan.cuts[374]! (B9057.plan.leaves addr% B9057 + 0x781c)[4]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨g, D, s, a, b, c, d, hpre, hpc, hcom, hlv, hok, hsl, hP, hr⟩ := s5F_iff.mp hA
  obtain ⟨hs5, Gc, Gi, hend, hins, hit, hb1, hres⟩ := hP
  have hz := i2_sizes hpre hlv hok.1 hok.2
  have hl28 := lvLen hpre
  have hF16 := iF_lt hlv hok.1 hok.2 hl28
  have ⟨hji, hin⟩ : b ≤ a ∧ a < iF m D g s - iB m D g s := by
    obtain ⟨-, -, -, -, hji, hin⟩ := hins; exact ⟨hji, hin⟩
  have hr' := hr
  simp only [S5.regs, RegsAre, List.cons_append, List.nil_append] at hr'
  obtain ⟨r9, r18, r20, r21, r27, r19, r22, -⟩ := hr'
  have v : ∀ i, (envIs m mh).vars i = mh.reg (Fin.ofNat 32 i) := fun _ => rfl
  have hres' : mh.reg (Fin.ofNat 32 10) = AeLessThan.res (ltR Gi (iB m D g s + b) (iB m D g s + b - 1)) := hres
  have c1 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, hres'] at c1
  try simp only [W5.res_and1] at c1
  have hlt : ltR Gi (iB m D g s + b) (iB m D g s + b - 1) = true := by
    cases h : ltR Gi (iB m D g s + b) (iB m D g s + b - 1)
    · rw [h] at c1; exact absurd c1 (by decide)
    · rfl
  have c2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r22] at c2
  try simp only [bne] at c2
  rw [W5.w_negP0 hb1 (by omega)] at c2
  have hsw := insIn_swap hins (by omega) hlt
  rw [show iB m D g s + b = iB m D g s + b - 1 + 1 by omega] at hsw
  have hb2 : b = 1 := by simpa using c2
  have hnext := insAt_next hsw (.inl (by omega))
  have c3 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20, r18] at c3
  try simp only [bne] at c3
  rw [W5.w_inc_eq (by omega) (by omega)] at c3
  have han : a + 1 ≠ iF m D g s - iB m D g s := by simpa using c3
  refine ⟨by simp, by dsimp only; simp only [bS5, bIs5]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  obtain ⟨hcom', hfk, hch, hw⟩ := W5.isCore (σ := fun j => (j + 24) % 48) hpre hcom hm' hso rfl (by decide) (by decide) rfl rfl
    r19 (show iB m D g s + b - 1 + 1 < len m by omega)
  have hsl' := slots_keepF hfk (by rfl) hsl
  have g9 : m'.reg (Fin.ofNat 32 9) = ip m (iB m D g s + (a + 1) - 1) := by
    rd hm' 9; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r9]
    rw [W5.ip_fwd24]; congr 1; omega
  have g18 : m'.reg (Fin.ofNat 32 18) = w (iF m D g s - iB m D g s) := by
    rd hm' 18; simp only [Sym.eval_var, v, r18]
  have g20 : m'.reg (Fin.ofNat 32 20) = w (a + 1) := by
    rd hm' 20; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r20]
    rw [show BitVec.ofNat 64 1 = w 1 from rfl, w_add]
  have g21 : m'.reg (Fin.ofNat 32 21) = w (2 ^ 64 - (a + 1)) := by
    rd hm' 21; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, v, r21]
    exact W5.w_negS (by omega) (by omega)
  have g27 : m'.reg (Fin.ofNat 32 27) = ptr m := by rd hm' 27; simp only [Sym.eval_var, v, r27]
  exit_intro
  all_goals dsimp only
  · exact he
  · exact s5F_iff.mpr ⟨g, D, s, a + 1, b, c, d, hpre, he, hcom', hlv, hok, hsl',
      ⟨hs5, Gc, _, hend, hnext, W5.is_swap hpre hit (show iB m D g s + b - 1 + 1 < len m by omega) hch hw, by omega, by omega⟩, g9, g18, g20, g21, g27, trivial⟩
  · simp only [bS5, bIs5]
    rw [bE5_s5 hsl' hlv hl28, bE5_s5 hsl hlv hl28, bRd5_of hsl', bRd5_of hsl,
      rg9_of g18 (by omega), rg9_of g20 (by omega),
      rg9_of r18 (by omega), rg9_of r20 (by omega), rgN9_of r22 (by omega) (by omega)]
    omega

end ZesuExec.Fn.SortBlock.C9057
