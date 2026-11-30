import ZesuExec.Fn.SortBlock.C9057.Plan
import ZesuExec.Fn.SortBlock.C9057.NetLemmas
import ZesuExec.Fn.SortBlock.C9057.Pow2
import ZesuExec.Vc.Tactics
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_9057`: the network loop's own cuts and leaves (programme plan S28)

As `C10553/LoopLeaves.lean` for this copy: the entry's `len ≥ 4` leaf to the loop head
`B9057+0x24c` (`entry_iter`, `C9057/Pow2.lean`), the loop head to the jump-table load `B9057+0x290`
(the other branch, to the range's end, is infeasible: `S + carry ≤ 8`), the jump-table leaf to the
five network entries, the range's end `B9057+0x20c` to the loop head and to the epilogue
(`len < 8`), and the tail the five networks share: the last pair's second comparison
(`B9057+0x18ec` → `B9057+0x18fc`), its outcome (`B9057+0x18fc` → the range's end or the swap), the swap
call (`B9057+0x1fc` → `B9057+0x204` → `B9057+0x20c`). The shared cuts' forms have the range length
existential; their leaves are proved for every `n` (`last_facts`; registers that are copies of
registers by `chkRen`). Open here: the range's end to the merge levels (`B9057+0x1a18`, leaf 1 of
`B9057+0x20c`, the levels' proof).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.Rotate (SliceIs RegsAre)

set_option maxRecDepth 8000

/-! ## Glue -/

section
variable {m mh m' : Machine} {k D : Nat}

theorem w_len (m : Machine) : w (len m) = m.reg 11 := by
  unfold len; simp [w]

theorem entry_slot {lS : SState} {off : Nat} {v : Sym} {val : Word}
    (hm : Match (env0 cfg m) lS m') (hr : 0 < lS.regions.length) (hs : slotR 0 off lS.mem = .val v)
    (hoff : off + 8 ≤ cfg.fs) (hv : v.eval (env0 cfg m) = val) :
    MergeInPlace.FrameU64 m' (frame cfg m) off val := by
  intro t ht
  have := hm.mem 0 (off + t) hr (by simp [env0, entryEnv, Env.size]; omega)
  rw [show (env0 cfg m).base 0 = frame cfg m by simp [env0, entryEnv, Env.base],
    slotR_val hs ht, hv] at this
  exact this

theorem envT_vars (m mh : Machine) : ∀ i < 32, (envT cfg m mh).vars i = mh.reg (Fin.ofNat 32 i) :=
  fun _ _ => rfl

theorem stepT_keep {lS : SState} (hc : Common cfg m mh) (hm : Match (envT cfg m mh) lS m')
    (hso : SameOutside (InWritable (envT cfg m mh) (ST cfg)) mh m') (hw : lS.mem = [])
    (h : Pre cfg m) (hr0 : 0 < lS.regions.length) : ∀ a, m'.mem a = mh.mem a := by
  have hfs := cfg.fs_le
  intro a
  by_cases hw' : InWritable (envT cfg m mh) (ST cfg) a
  · obtain ⟨r, R, j, hR, hwr, hj, rfl⟩ := hw'
    have hr : r = 0 := by
      rcases Nat.lt_or_ge r 1 with hc | hc
      · omega
      · rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | h2
        · simp [ST, entryState, wordR] at hR; subst hR; simp at hwr
        · simp [ST, entryState, List.getElem?_eq_none (show [frameR cfg, wordR].length ≤ r by simp; omega)] at hR
    subst hr
    have hj' : j < cfg.fs := by simpa [envT, entryEnv, Env.size] using hj
    rw [hm.mem 0 j hr0 hj, hw]
    simp only [memByte, List.find?_nil, Env.byte0, envT, entryEnv, Env.base, List.getD_cons_zero]
    have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by omega)
    rw [← frame_eq_low h hj'] at this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
    simp [hb']
  · exact hso a hw'

/-- A run from `SF` that stores nothing keeps the frame. -/
theorem stepF_keep {lS : SState} (hc : Common cfg m mh) (hm : Match (envF cfg m mh) lS m')
    (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m') (hw : lS.mem = [])
    (h : Pre cfg m) (hr0 : 0 < lS.regions.length) : ∀ a, m'.mem a = mh.mem a := by
  have hfs := cfg.fs_le
  intro a
  by_cases hw' : InWritable (envF cfg m mh) (SF cfg) a
  · obtain ⟨j, hj, rfl⟩ := inW_F hw'
    rw [show frame cfg m = (envF cfg m mh).base 0 by simp [envF, entryEnv, Env.base],
      hm.mem 0 j hr0 (by simpa [envF, entryEnv, Env.size] using hj), hw]
    simp only [memByte, List.find?_nil, Env.byte0, envF, entryEnv, Env.base, List.getD_cons_zero]
    have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by omega)
    rw [← frame_eq_low h hj] at this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
    simp [hb']
  · exact hso a hw'

theorem tbl_rodata : ∀ t < 5, ∀ j < 8, (zesuImage.rodataByte? (sym% B9057.jt0 + 0x0 + 8 * t + j)).isSome := by
  decide

/-- The network entries by `S + carry - 4`. -/
def armPc (t : Nat) : Nat := [addr% B9057 + 0x2b4, addr% B9057 + 0x3a8, addr% B9057 + 0x330, addr% B9057 + 0x36c, addr% B9057 + 0x2ec][t]!

theorem tbl_words : ∀ t < 5, Machine.ofBytesLE (byteList
    (fun j => BitVec.ofNat 8 ((zesuImage.rodataByte? (sym% B9057.jt0 + 0x0 + 8 * t + j)).getD 0)) 0 8) =
      w (armPc t) := by
  decide

theorem byteList_congr' {f g : Nat → Byte} : ∀ {k n : Nat},
    (∀ j, k ≤ j → j < k + n → f j = g j) → byteList f k n = byteList g k n
  | _, 0, _ => rfl
  | k, n + 1, h => by
    simp only [byteList]
    rw [h k (Nat.le_refl _) (by omega), byteList_congr' fun j h1 h2 => h j (by omega) (by omega)]

theorem tbl_word (hro : RodataLoaded zesuImage mh) {t : Nat} (ht : t < 5)
    (h10 : mh.reg 10 = w (sym% B9057.jt0 + 0x0 + 8 * t)) :
    (Sym.init 1 0 8).eval (envT cfg m mh) = w (armPc t) := by
  rw [← tbl_words t ht]
  simp only [Sym.eval]
  congr 1
  refine byteList_congr' fun j _ hj => ?_
  show (mh.mem ((envT cfg m mh).base 1 + BitVec.ofNat 64 j)).getD 0 = _
  rw [show (envT cfg m mh).base 1 = mh.reg 10 by simp [envT, entryEnv, Env.base], h10,
    show w (sym% B9057.jt0 + 0x0 + 8 * t) + BitVec.ofNat 64 j = BitVec.ofNat 64 (sym% B9057.jt0 + 0x0 + 8 * t + j) by
      simp only [w]; rw [BitVec.ofNat_add (sym% B9057.jt0 + 0x0 + 8 * t) j]]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (tbl_rodata t ht j (by omega))
  rw [hro _ _ hb, hb]
  rfl

theorem cutT_facts (h : Pre cfg m) (hc : Common cfg m mh) {t : Nat} (ht : t < 5)
    (h10 : mh.reg 10 = w (sym% B9057.jt0 + 0x0 + 8 * t)) :
    Env.WF (envT cfg m mh) (ST cfg) ∧ Match (envT cfg m mh) (ST cfg) mh := by
  have hfs := cfg.fs_le
  obtain ⟨hro, h2, h8, -, hpres, -⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hw : (mh.reg 10).toNat = sym% B9057.jt0 + 0x0 + 8 * t := by
    rw [h10]; simp only [w, BitVec.toNat_ofNat]; omega
  refine ⟨entry_wf (m := mh) [((frame cfg m, cfg.fs), frameR cfg), ((mh.reg 10, 8), wordR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · exact frame_regionOk h
    · refine ⟨by simp [wordR], by simp [wordR, Nat.mod_one], ?_⟩
      simp only [wordR, Bool.false_eq_true, if_false, hw]
      simp only [Machine.readable, Machine.inRange, Layout.rodataLo, Layout.rodataHi, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      left; left; omega
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint, false_implies, implies_true]
    rw [hw, hf]; simp only [Layout.ramLo, cfg_stack, cfg_fs] at hlo ⊢; omega
  · refine entry_match (fun i _ s hs => ?_) (fun r j hr hj => ?_) (by simp)
    · by_cases e2 : i.val = 2
      · simp only [e2, if_true, Option.some.injEq] at hs; subst hs
        have : i = 2 := Fin.ext e2
        subst this
        simp [Sym.eval, entryEnv, Env.base, h2]
      · by_cases e8 : i.val = 8
        · simp only [e8, if_true, if_false, Option.some.injEq, show (8 : Nat) ≠ 2 by decide] at hs
          subst hs
          have : i = 8 := Fin.ext e8
          subst this
          simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
          rw [show mh.reg 8 = m.reg 2 from h8]; unfold frame; exact ofInt_cancel _ _
        · by_cases e10 : i.val = 10
          · simp only [e10, if_true, if_false, Option.some.injEq, show (10 : Nat) ≠ 2 by decide,
              show (10 : Nat) ≠ 8 by decide] at hs
            subst hs
            have : i = 10 := Fin.ext e10
            subst this
            simp [Sym.eval, entryEnv, Env.base]
          · simp [e2, e8, e10] at hs
    · simp at hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < cfg.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low h hj']; exact hpres _ (by omega)
      · have hj' : j < 8 := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_succ, List.getD_cons_zero]
        rw [h10, show w (sym% B9057.jt0 + 0x0 + 8 * t) + BitVec.ofNat 64 j = BitVec.ofNat 64 (sym% B9057.jt0 + 0x0 + 8 * t + j) by
          simp only [w]; rw [BitVec.ofNat_add (sym% B9057.jt0 + 0x0 + 8 * t) j]]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (tbl_rodata t ht j hj')
        rw [hro _ _ hb]; rfl

/-- Values that do not depend on the range `k`, the network or its swaps. -/
def kFree (l : List (Nat × NT)) : Bool :=
  l.all fun p => match p.2 with | .c _ | .ln | .dD | .dS | .dR | .ptrc _ => true | _ => false

theorem NT.eval_k {t : NT} {n j : Nat}
    (h : (match t with | .c _ | .ln | .dD | .dS | .dR | .ptrc _ => true | _ => false) = true)
    (k' n' j' : Nat) : NT.eval m k D n j t = NT.eval m k' D n' j' t := by
  cases t <;> simp_all [NT.eval]

theorem regsAre_k {n j k' n' j' : Nat} : ∀ {l : List (Nat × NT)}, kFree l = true →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k D n j)) →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k' D n' j'))
  | [], _, _ => trivial
  | (r, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [kFree, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_k hl.1]; exact h1, regsAre_k hl.2 h2⟩

theorem slotsOk_k {n j k' n' j' : Nat} : ∀ {l : List (Nat × NT)}, kFree l = true →
    SlotsOk m mh k D n j l → SlotsOk m mh k' D n' j' l
  | [], _, _ => trivial
  | (o, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [kFree, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_k hl.1]; exact h1, slotsOk_k hl.2 h2⟩

theorem sorts_of_inv (hlo : LoopOk m k D) (hl8 : len m < 8) (h : InvItems m mh k D true) :
    Sorts m mh := by
  obtain ⟨hD0, hD4, hD8, hk, -⟩ := hlo
  have hD : D = 1 := by omega
  subst hD
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨Gc, hinv, hs⟩ := h
  have h1 := hinv.1 0 (by simp)
  have e0 : decAt (sS m 1) (sR m 1) 1 0 = 0 := decAt_zero
  have e1 : decAt (sS m 1) (sR m 1) 1 (0 + 1) = len m := by simp [decAt, sS, sR, Nat.mod_one]
  rw [e0, e1, Nat.sub_zero] at h1
  have hr : ∀ G : Nat → Nat → Byte, rowsAt cfg.E G 0 (len m) = rows cfg.E G (len m) := fun G => by
    simp [rowsAt, rows]
  rw [hr, hr] at h1
  exact ⟨Gc, hs, h1⟩

theorem slot_eval {off : Nat} {t : NT} {ss : List (Nat × NT)} {k n j : Nat}
    (hs : SlotsOk m mh k D n j ss) (hm : (off, t) ∈ ss) :
    (Sym.init 0 off 8).eval (envF cfg m mh) = NT.eval m k D n j t :=
  init_frame (fun _ => rfl) (MergeInPlace.SlotsAre.get hs (List.mem_map.mpr ⟨_, hm, rfl⟩))

theorem ExitGoal.jump_of_at {P : Plan Machine zesuImage} {g : Machine} {m' : Machine} {rem pc : Nat}
    {t : Sym} (htail : P.tail pc = none) (h : ExitGoal P g m' rem (.at pc)) :
    ExitGoal P g m' rem (.jumpInd t) := by
  simp only [ExitGoal, htail] at h; exact h

theorem carry_le (hlo : LoopOk m k D) : sS m D + (if nc m D k then 0 else 1) ≤ 8 := by
  have hS := S_bounds hlo
  split <;> omega

/-! ### Registers that are copies of registers -/

/-- Each target register `(r, t)` is a copy of a source register holding `t`. -/
def chkRen (lS : SState) (rs : List (Nat × NT)) : List (Nat × NT) → Bool
  | [] => true
  | (r, t) :: tgt => (decide (r < 32) && (match lS.reg r with
      | .var r' => decide (r' < 32) && decide (lk rs r' = some t)
      | _ => false)) && chkRen lS rs tgt

theorem regs_of_ren {lS : SState} {env : Env} {rs tgt : List (Nat × NT)} {f : NT → Word}
    (hm : Match env lS m') (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh (rs.map fun p => (p.1, f p.2))) (hc : chkRen lS rs tgt = true) :
    RegsAre m' (tgt.map fun p => (p.1, f p.2)) := by
  induction tgt with
  | nil => trivial
  | cons p tgt ih =>
    obtain ⟨r, t⟩ := p
    simp only [chkRen, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hr32, hf⟩, hc⟩ := hc
    refine ⟨?_, ih hc⟩
    split at hf
    · next r' hrr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      rw [ZesuExec.Fn.Rotate.reg_at hm r hr32, hrr, Sym.eval_var, hv _ hf.1]
      exact regsAre_get hr (List.mem_map.mpr ⟨_, lk_mem hf.2, rfl⟩)
    · cases hf

/-- The last pair of each network: an index below the length, its elements in order. -/
theorem last_facts {n : Nat} (h4 : 4 ≤ n) (h8 : n ≤ 8) :
    (network n).length - 1 < (network n).length ∧
      ((network n)[(network n).length - 1]!).1 < ((network n)[(network n).length - 1]!).2 ∧
      ((network n)[(network n).length - 1]!).2 < n ∧
      (network n).length - 1 + 1 = (network n).length := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    decide

end

/-! ## The entry (`len ≥ 4`) -/

def entryEx : List Write :=
  [⟨0, 112, 8, stepS (.var 11)⟩, ⟨0, 120, 8, denomS (.var 11)⟩, ⟨0, 128, 8, numerS (.var 11)⟩,
   ⟨0, 104, 8, .var 11⟩, ⟨0, 248, 8, .ptr 1 0⟩]

/-- Entry → loop head: the iterator of `Iterator.init(len, 4)` (`entry_iter`), the loop's frame
slots, the invariant after no range (`loopInv_zero`). -/
theorem B9057.leaf_0_0 : LeafGoal B9057.plan B9057.plan.cuts[0]! (B9057.plan.leaves addr% B9057)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨rfl, hpc, hpre⟩ := fE_iff.mp hA
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_var, Sym.eval_lit, env0, entryEnv] at hc0
  have h28 := len_lt hpre
  have h4 : 4 ≤ len mh := by
    unfold len
    simp only [show (Fin.ofNat 32 11 : Fin 32) = 11 from rfl, BitVec.ult, BitVec.toNat_ofNat,
      decide_eq_true_eq] at hc0
    omega
  obtain ⟨D, hD0, hD4, hD8, hpow, h22, h24, h128⟩ := entry_iter h4 h28
  have hlo : LoopOk mh 0 D := ⟨hD0, hD4, hD8, hD0, hpow⟩
  refine ⟨by simp, by simp [bound], fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := entry_step_ex (ex := entryEx) hpre hm' hso rfl (by decide) (by decide) rfl rfl rfl
  have hb : ∀ off v val,
      slotR 0 off (entryEx ++ (cfg.saved.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write)).reverse) = .val v →
      off + 8 ≤ cfg.fs → v.eval (env0 cfg mh) = val → MergeInPlace.FrameU64 m' (frame cfg mh) off val :=
    fun off v val h1 h2 h3 => entry_slot hm' (by decide) h1 h2 h3
  have hp : (Sym.ptr 1 0).eval (env0 cfg mh) = ptr mh + w 0 := by
    simp [Sym.eval, env0, entryEnv, Env.base, ptr]
  have hdc : dec mh D 0 = 0 := decAt_zero
  have hnm : num mh D 0 = 0 := by simp [num, numAt]
  have hsl : SlotsOk mh m' 0 D 0 0
      [(104, .ln), (112, .dS), (120, .dD), (128, .dR), (248, .ptrc 0)] := by
    simp only [SlotsOk, List.map, MergeInPlace.SlotsAre, NT.eval]
    exact ⟨hb 104 (.var 11) _ rfl (by decide) (w_len mh).symm,
      hb 112 (stepS (.var 11)) _ rfl (by decide) h24,
      hb 120 (denomS (.var 11)) _ rfl (by decide) h22,
      hb 128 (numerS (.var 11)) _ rfl (by decide) h128,
      hb 248 (.ptr 1 0) _ rfl (by decide) hp, trivial⟩
  have r10 : m'.reg (Fin.ofNat 32 10) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 10]; rfl
  have r18 : m'.reg (Fin.ofNat 32 18) = w 0 := by rw [ZesuExec.Fn.Rotate.reg_at hm' 18]; rfl
  have r22 : m'.reg (Fin.ofNat 32 22) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]
    have : ((runE_leaves[0]!).S.reg 22).eval (env0 cfg mh) = w D := by rw [reg22_eq]; exact h22
    exact this
  have r24 : m'.reg (Fin.ofNat 32 24) = w (len mh / D) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]
    have : ((runE_leaves[0]!).S.reg 24).eval (env0 cfg mh) = w (len mh / D) := by
      rw [reg24_eq]; exact h24
    exact this
  exit_intro
  all_goals dsimp only
  · exact he
  · refine netF_mk (n := 0) hpre he hst.1 hlo (.inl rfl) hsl
      ⟨G0 cfg mh, loopInv_zero cfg _ _ _ _, hst.2⟩ trivial ?_
    simp only [RegsAre, List.map, NT.eval, hdc, hnm]
    exact ⟨r10, r18, r22, r24, trivial⟩
  · rw [bN_eq r18 (by decide)]; unfold netB bound; omega

/-! ## The loop head -/

theorem B9057.cut_24c : CutOK B9057.plan B9057.plan.cuts[8]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

/-- Loop head → jump-table load: `numerator + R`, its test (slot `384`) and carry, the table
word's address. -/
theorem B9057.leaf_24c_1 : LeafGoal B9057.plan B9057.plan.cuts[8]! (B9057.plan.leaves addr% B9057 + 0x24c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  have hb0 := bN_dc (rd := 18) (L := 524288) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hR := regs_of_chk (n := 0) (j := 0) (j' := 0) (fr := 0) (sub := id) (red := redOf 0 0)
    (tgt := [(10, .tbl), (18, .dc), (25, .carry), (26, .numR)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) sub_id redOf_ok hlo (len_lt hpre) (by decide +kernel)
  have hS := slots_of_chk (n := 0) (j := 0) (j' := 0) (fr := 0) (sub := id) (red := redOf 0 0)
    (tgt := [(104, .ln), (112, .dS), (120, .dD), (128, .dR), (248, .ptrc 0), (384, .flag)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])
    (by simp [envF, entryEnv, Env.base]) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact netF_mk (n := 0) hpre he hst.1 hlo (.inl rfl) hS (invItems_keep_mem hst.2 hP) trivial hR
  · have hb1 := bN_dc (rd := 18) (L := 524224) hR (by decide) hpre hlo
    rw [hb0, hb1]; omega

/-- Loop head → the range's end is infeasible: `4 < S + carry - 4` fails as `S + carry ≤ 8`. -/
theorem B9057.leaf_24c_0 : LeafGoal B9057.plan B9057.plan.cuts[8]! (B9057.plan.leaves addr% B9057 + 0x24c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  exfalso
  have hc0 := hc _ List.mem_cons_self
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  have s128 := slot_eval (off := 128) (t := .dR) hsl (by decide)
  simp only [RegsAre, List.map, NT.eval] at hr2 s128
  obtain ⟨h10, -, h22, h24, -⟩ := hr2
  simp only [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] at hc0
  simp only [Sym.eval, envF, entryEnv] at s128
  have hS := S_bounds hlo
  have hcl := carry_le (k := k) hlo
  have hnl := numAt_lt (R := sR m D) hlo.1 k
  have hr := sR_lt hlo
  have hD : D < 2 ^ 28 := by have := len_lt hpre; have := hlo.2.1; omega
  simp only [s128] at hc0
  simp only [h10, h22, h24] at hc0
  have hx : (w (sS m D)).toNat = sS m D := by simp only [w, BitVec.toNat_ofNat]; omega
  generalize w (sS m D) = x at hc0 hx
  have hnum : num m D k = numAt (sR m D) D k := rfl
  by_cases h : numAt (sR m D) D k + sR m D < D
  · have e : (w (num m D k) + w (sR m D)).ult (w D) = true := by
      simp only [BitVec.ult, BitVec.toNat_add, w, BitVec.toNat_ofNat, decide_eq_true_eq, hnum]; omega
    rw [e, if_pos rfl, show ((1 : BitVec 64) ^^^ 1#64) = 0 by decide] at hc0
    simp only [BitVec.ult, decide_eq_true_eq] at hc0
    bv_omega
  · have e : (w (num m D k) + w (sR m D)).ult (w D) = false := by
      simp only [BitVec.ult, BitVec.toNat_add, w, BitVec.toNat_ofNat, decide_eq_false_iff_not, hnum]; omega
    rw [e, if_neg (by decide), show ((0 : BitVec 64) ^^^ 1#64) = 1 by decide] at hc0
    simp only [BitVec.ult, decide_eq_true_eq] at hc0
    bv_omega

/-! ## The jump table -/

theorem tbl_reg {m mh : Machine} {k D : Nat} {rs : List (Nat × NT)} (hlo : LoopOk m k D)
    (hr : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D 0 0))) (hm : (10, NT.tbl) ∈ rs) :
    sS m D + (if nc m D k then 0 else 1) - 4 < 5 ∧
      mh.reg 10 = w (sym% B9057.jt0 + 0x0 + 8 * (sS m D + (if nc m D k then 0 else 1) - 4)) := by
  have hcl := carry_le (k := k) hlo
  have hS := S_bounds hlo
  refine ⟨by omega, ?_⟩
  have := regsAre_get hr (List.mem_map.mpr ⟨_, hm, rfl⟩)
  simp only [NT.eval, tblA] at this
  rw [← this]; rfl

theorem B9057.cut_290 : CutOK B9057.plan B9057.plan.cuts[9]! := by
  cut_intro
  intro m mh hA
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  obtain ⟨ht, h10⟩ := tbl_reg hlo hr2 (by decide)
  exact ⟨(cutT_facts hpre hcom ht h10).1, (cutT_facts hpre hcom ht h10).2, hcom.1, hpc⟩

/-- The jump-table leaf: the word is the entry of the network of `S + carry` (`armPc`). -/
theorem B9057.leaf_290_0 : LeafGoal B9057.plan B9057.plan.cuts[9]! (B9057.plan.leaves addr% B9057 + 0x290)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  obtain ⟨ht, h10⟩ := tbl_reg hlo hr2 (by decide)
  have hn' := rangeN_of hlo
  have hcl := carry_le (k := k) hlo
  have hS4 := S_bounds hlo
  generalize hc' : (if nc m D k then 0 else 1) = c at ht h10 hn' hcl
  generalize ht' : sS m D + c - 4 = t at ht h10
  have htw := tbl_word (m := m) hcom.1 ht h10
  have hand : ∀ t < 5, (w (armPc t) &&& BitVec.ofNat 64 18446744073709551614) = w (armPc t) := by decide
  have hal : ∀ t < 5, (w (armPc t)).toNat % 4 = 0 := by decide
  have htgt : (Sym.bin .and (.init 1 0 8) (.lit 18446744073709551614)).eval (envT cfg m mh) =
      w (armPc t) := by
    rw [Sym.eval_bin, htw, Sym.eval_lit]; exact hand t ht
  have hb0 := bN_dc (rd := 18) (L := 524224) hr2 (by decide) hpre hlo
  refine ⟨fun o ho => ?_, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  · simp only [List.mem_singleton] at ho; subst ho
    show ((Sym.bin .and (.init 1 0 8) (.lit 18446744073709551614)).eval (envT cfg m mh)).toNat % 4 = 0
    rw [htgt]; exact hal t ht
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  rw [htgt] at he
  have hkeep := stepT_keep hcom hm' hso rfl hpre (by decide)
  have hs2 := sp_s0_kept hcom hm' (by simp [envT, entryEnv, Env.base]) rfl rfl
  have hcom' := common_keep hpre hcom hkeep hs2.1 hs2.2
  have hR := regs_of_chk (n := 0) (j := 0) (j' := 0) (fr := 0) (sub := id) (red := redOf 0 0)
    (tgt := [(18, .dc), (19, .item 0 0), (25, .carry), (26, .numR)])
    hm' (envT_vars m mh) hr2 hsl (fun _ => rfl) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have hS := slots_of_chk (n := 0) (j := 0) (j' := 0) (fr := 0) (sub := id) (red := redOf 0 0)
    (tgt := [(104, .ln), (112, .dS), (120, .dD), (128, .dR), (248, .ptrc 0), (384, .flag)])
    hm' (envT_vars m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envT, entryEnv, Env.size, cfg_fs])
    (by simp [envT, entryEnv, Env.base]) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have hI := invItems_keep_mem (m' := m') (fun e _ o _ => hkeep _) hP
  have hb1 := bN_dc (rd := 18) (L := 524160) hR (by decide) hpre hlo
  have hpcm : m'.pc.toNat = armPc t := by
    rw [he]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have key : ∀ n, n ≠ 0 → RangeN m k D n →
      (netF (armPc t) n (.net 0) [(18, .dc), (19, .item 0 0), (25, .carry), (26, .numR)]
        [(104, .ln), (112, .dS), (120, .dD), (128, .dR), (248, .ptrc 0), (384, .flag)]).A m m' :=
    fun n _ hn => netF_mk hpre hpcm hcom' hlo (.inr hn) (slotsOk_nj (by decide) hS)
      ⟨netItems_init hI, Nat.zero_le _⟩ trivial (regsAre_nj (by decide) hR)
  have hbud : bN 18 524160 m m' ≤ bN 18 524224 m mh - 9 := by rw [hb0, hb1]; omega
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · refine ExitGoal.jump_of_at (pc := addr% B9057 + 0x2b4) (by rfl) ?_
    exit_intro
    all_goals dsimp only
    · exact hpcm
    · exact key 4 (by decide) (by rw [show 4 = sS m D + c by omega]; exact hn')
    · exact hbud
  · refine ExitGoal.jump_of_at (pc := addr% B9057 + 0x3a8) (by rfl) ?_
    exit_intro
    all_goals dsimp only
    · exact hpcm
    · exact key 5 (by decide) (by rw [show 5 = sS m D + c by omega]; exact hn')
    · exact hbud
  · refine ExitGoal.jump_of_at (pc := addr% B9057 + 0x330) (by rfl) ?_
    exit_intro
    all_goals dsimp only
    · exact hpcm
    · exact key 6 (by decide) (by rw [show 6 = sS m D + c by omega]; exact hn')
    · exact hbud
  · refine ExitGoal.jump_of_at (pc := addr% B9057 + 0x36c) (by rfl) ?_
    exit_intro
    all_goals dsimp only
    · exact hpcm
    · exact key 7 (by decide) (by rw [show 7 = sS m D + c by omega]; exact hn')
    · exact hbud
  · refine ExitGoal.jump_of_at (pc := addr% B9057 + 0x2ec) (by rfl) ?_
    exit_intro
    all_goals dsimp only
    · exact hpcm
    · exact key 8 (by decide) (by rw [show 8 = sS m D + c by omega]; exact hn')
    · exact hbud

/-! ## The range's end -/

theorem B9057.cut_20c : CutOK B9057.plan B9057.plan.cuts[15]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

/-- Range's end → loop head (`decimal < len`): the iterator one range further (`decAt_succ`,
`numAt_succ`). -/
theorem B9057.leaf_20c_0 : LeafGoal B9057.plan B9057.plan.cuts[15]! (B9057.plan.leaves addr% B9057 + 0x20c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  have hR0 := hr2
  simp only [RegsAre, List.map, NT.eval] at hR0
  obtain ⟨h18, h19, h25, h26, -⟩ := hR0
  have s104 := slot_eval (off := 104) (t := .ln) hsl (by decide)
  have s112 := slot_eval (off := 112) (t := .dS) hsl (by decide)
  have s120 := slot_eval (off := 120) (t := .dD) hsl (by decide)
  simp only [NT.eval] at s104 s112 s120
  have hr := sR_lt hlo
  have hS := S_bounds hlo
  have hl28 := len_lt hpre
  have hD : D < 2 ^ 28 := by have := hlo.2.1; omega
  have hn' := numAt_lt (R := sR m D) hlo.1 k
  have hdl := dec_le_len hlo
  have hsucc := decAt_succ (S := sS m D) hr k
  have hnum := numAt_succ hr k
  have hdec : mh.reg (Fin.ofNat 32 18) + (Sym.init 0 112 8).eval (envF cfg m mh) +
      mh.reg (Fin.ofNat 32 25) = w (dec m D (k + 1)) := by
    rw [h18, h25, s112]
    simp only [dec, hsucc]
    by_cases h : numAt (sR m D) D k + sR m D < D <;>
      simp [nc, num, h, w, BitVec.ofNat_add, Nat.add_assoc, BitVec.add_assoc]
  have hc0 := hc _ List.mem_cons_self
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, BinOp.eval,
    envF_vars cfg m mh _ (by decide : 18 < 32), envF_vars cfg m mh _ (by decide : 25 < 32)] at hc0
  rw [hdec, s104] at hc0
  have hdlt : dec m D (k + 1) < len m := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at hc0; omega
  have hk1 : k + 1 < D := by
    rcases Nat.lt_or_ge (k + 1) D with h | h
    · exact h
    · have h' : k + 1 = D := by have := hlo.2.2.2.1; omega
      simp only [dec] at hdlt
      rw [h', decAt_D hr, ← len_eq hlo] at hdlt; omega
  have hlo' : LoopOk m (k + 1) D := ⟨hlo.1, hlo.2.1, hlo.2.2.1, hk1, hlo.2.2.2.2⟩
  have hb0 := bN_dc (rd := 18) (L := 64) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hS := slots_of_chk (n := 0) (j := 0) (j' := 0) (fr := 0) (sub := id) (red := redOf 0 0)
    (tgt := [(104, .ln), (112, .dS), (120, .dD), (128, .dR), (248, .ptrc 0)])
    hm' (envF_vars cfg m mh) hr2 hsl (fun _ => rfl) (by decide) (by simp [envF, entryEnv, Env.size, cfg_fs])
    (by simp [envF, entryEnv, Env.base]) sub_id redOf_ok hlo (len_lt hpre) (by decide)
  have g18 : m'.reg (Fin.ofNat 32 18) = w (dec m D (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 18]
    show Sym.eval _ (Sym.bin .add (Sym.bin .add (Sym.var 18) (Sym.init 0 112 8)) (Sym.var 25)) = _
    simp only [Sym.eval_bin, Sym.eval_var, BinOp.eval, envF_vars cfg m mh _ (by decide : 18 < 32),
      envF_vars cfg m mh _ (by decide : 25 < 32)]
    exact hdec
  have g22 : m'.reg (Fin.ofNat 32 22) = w D := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 22]; exact s120
  have g24 : m'.reg (Fin.ofNat 32 24) = w (sS m D) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 24]; exact s112
  have g10 : m'.reg (Fin.ofNat 32 10) = w (num m D (k + 1)) := by
    rw [ZesuExec.Fn.Rotate.reg_at hm' 10]
    show Sym.eval _ (Sym.bin .sub (Sym.var 26) (Sym.bin .and (Sym.bin .add (Sym.var 19)
      (Sym.lit 18446744073709551615)) (Sym.init 0 120 8))) = _
    simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
      envF_vars cfg m mh _ (by decide : 26 < 32), envF_vars cfg m mh _ (by decide : 19 < 32)]
    rw [h19, s120, h26]
    simp only [num, hnum, nc]
    by_cases h : numAt (sR m D) D k + sR m D < D
    · simp only [h, decide_true, if_true]
      apply BitVec.eq_of_toNat_eq
      simp only [show (1#64 + 18446744073709551615#64 : BitVec 64) = 0#64 from by decide,
        BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_and, w]
      omega
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (0#64 + 18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 from by decide,
        BitVec.allOnes_and]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
      omega
  exit_intro
  all_goals dsimp only
  · exact he
  · refine netF_mk (n := 0) hpre he hst.1 hlo' (.inl rfl) (slotsOk_k (by decide) hS) ?_ trivial ?_
    · obtain ⟨Gc, hi, hs⟩ := invItems_keep_mem hst.2 hP
      exact ⟨Gc, by simpa using hi, hs⟩
    · simp only [RegsAre, List.map, NT.eval]
      exact ⟨g10, g18, g22, g24, trivial⟩
  · rw [bN_eq g18 (by omega), hb0]
    simp only [dec] at hsucc ⊢
    unfold netB
    have : decAt (sS m D) (sR m D) D k + 4 ≤ decAt (sS m D) (sR m D) D (k + 1) := by rw [hsucc]; omega
    simp only [dec] at hdlt
    omega

/-- Range's end → epilogue (`len < 8`: one range, `D = 1`): the items are sorted. -/
theorem B9057.leaf_20c_2 : LeafGoal B9057.plan B9057.plan.cuts[15]! (B9057.plan.leaves addr% B9057 + 0x20c)[2]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  have s104 := slot_eval (off := 104) (t := .ln) hsl (by decide)
  simp only [NT.eval] at s104
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_lit] at hc1
  rw [s104] at hc1
  have hl8 : len m < 8 := by
    have := len_lt hpre
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq] at hc1; omega
  have hb0 := bN_dc (rd := 18) (L := 64) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  exit_intro
  all_goals dsimp only
  · exact he
  · exact epiF_iff.mpr ⟨hpre, he, hst.1, sorts_of_inv hlo hl8 (invItems_keep_mem hst.2 hP)⟩
  · rw [hb0]; unfold netB; omega

/-! ## The shared tail -/

theorem B9057.cut_1fc : CutOK B9057.plan B9057.plan.cuts[16]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B9057.cut_204 : CutOK B9057.plan B9057.plan.cuts[17]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B9057.cut_18ec : CutOK B9057.plan B9057.plan.cuts[18]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

theorem B9057.cut_18fc : CutOK B9057.plan B9057.plan.cuts[19]! := by
  cut_intro
  intro m mh hA
  exact cutF_of_net hA

/-- `B9057+0x1fc` → `B9057+0x204`: the pair's elements into `a0`, `a1`. -/
theorem B9057.leaf_1fc_0 : LeafGoal B9057.plan B9057.plan.cuts[16]! (B9057.plan.leaves addr% B9057 + 0x1fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, n, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  simp only [nn, if_true, Ph.isInv, Ph.j, Ph.P, Ph.regs] at hn hsl hP hr1 hr2
  have hn' : RangeN m k D n := hn.resolve_left (by decide)
  have hb0 := bN_dc (rd := 18) (L := 166) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hkeep := stepF_keep hcom hm' hso rfl hpre (by decide)
  have hR := regs_of_ren (tgt := [(10, .px), (11, .py), (18, .dc), (19, .flag), (25, .carry), (26, .numR)])
    hm' (envF_vars cfg m mh) hr2 (by decide)
  obtain ⟨hi, hj, hcd⟩ := hP
  exit_intro
  all_goals dsimp only
  · exact he
  · exact netF_mk0 (n' := n) hpre he hst.1 hlo (.inr hn')
      (slots_keep hpre (fun j _ => hkeep _) hsl (by decide)) ⟨netItems_keep_mem hst.2 hi, hj, hcd⟩ trivial hR
  · have hb1 := bN_dc (rd := 18) (L := 156) hR (by decide) hpre hlo
    rw [hb0, hb1]; omega

/-- `B9057+0x204` → `mem.swap` of the last pair → the range's end: the network done. -/
theorem B9057.leaf_204_0 : LeafGoal B9057.plan B9057.plan.cuts[17]! (B9057.plan.leaves addr% B9057 + 0x204)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, n, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  simp only [nn, if_true, Ph.isInv, Ph.j, Ph.P, Ph.regs, J.val] at hn hsl hP hr1 hr2
  have hn' : RangeN m k D n := hn.resolve_left (by decide)
  obtain ⟨hn4, hn8⟩ := rangeN_bounds hlo hn'
  obtain ⟨hjl, -, -, hjs⟩ := last_facts hn4 hn8
  obtain ⟨hi, hj, hcd⟩ := hP
  have hb0 := bN_dc (rd := 18) (L := 156) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hkeep := stepF_keep hcom hm' hso rfl hpre (by decide)
  have hR := regs_of_ren (tgt := [(10, .px), (11, .py), (18, .dc), (19, .flag), (25, .carry), (26, .numR)])
    hm' (envF_vars cfg m mh) hr2 (by decide)
  obtain ⟨h10, h11, hR'⟩ := hR
  simp only [NT.eval] at h10 h11
  replace h10 : m'.reg 10 = _ := h10
  replace h11 : m'.reg 11 = _ := h11
  have h1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x20c := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  replace h1 : m'.reg 1 = _ := h1
  have hsl' := slots_keep hpre (fun j _ => hkeep _) hsl (by decide)
  have hi' := netItems_keep_mem hst.2 hi
  exit_intro
  all_goals dsimp only
  · exact he
  · exact net_swap_pre hpre hst.1 hlo hn' hj hi' rfl h10 h11 (by unfold RetAligned; rw [h1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := netItems_swap hpre hst.1 hlo hn' hj hcd hi' rfl h10 h11 hpost
  · rw [hq.2.2.1, h1]; decide
  · refine netF_mk0 (n' := n) hpre (by rw [hq.2.2.1, h1]; decide) hq.1 hlo (.inl rfl)
      (slotsOk_nj (by decide) (slots_swap hpre hq.2.2.2.2 hsl' (by decide))) ?_ trivial
      (regsAre_nj (by decide) (regsAre_call hq.2.2.2.1 (by decide) hR'))
    have := hq.2.1
    rw [hjs] at this
    exact invItems_done hlo hn' hn4 hn8 this
  · have hb1 := bN_dc (rd := 18) (L := 64) (regsAre_call hq.2.2.2.1 (by decide) hR') (by decide) hpre hlo
    rw [hb0, hb1]; simp only [swapC, MemSwap.C9080.bound]; omega

/-- `B9057+0x18ec` → the last pair's second comparison `lt(items[x], items[y])` → `B9057+0x18fc`. -/
theorem B9057.leaf_18ec_0 : LeafGoal B9057.plan B9057.plan.cuts[18]! (B9057.plan.leaves addr% B9057 + 0x18ec)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, n, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  simp only [nn, if_true, Ph.isInv, Ph.j, Ph.P, Ph.regs, J.val] at hn hsl hP hr1 hr2
  have hn' : RangeN m k D n := hn.resolve_left (by decide)
  obtain ⟨hn4, hn8⟩ := rangeN_bounds hlo hn'
  obtain ⟨hjl, hxy, hy, -⟩ := last_facts hn4 hn8
  obtain ⟨hi, hj, hl1, hord0⟩ := hP
  have hb0 := bN_dc (rd := 18) (L := 589) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hkeep := stepF_keep hcom hm' hso rfl hpre (by decide)
  have hR := regs_of_ren (tgt := [(10, .px), (11, .py), (18, .dc), (19, .flag), (20, .px), (21, .py),
    (25, .carry), (26, .numR)]) hm' (envF_vars cfg m mh) hr2 (by decide)
  obtain ⟨h10, h11, hR'⟩ := hR
  simp only [NT.eval] at h10 h11
  replace h10 : m'.reg 10 = _ := h10
  replace h11 : m'.reg 11 = _ := h11
  have h1 : m'.reg (Fin.ofNat 32 1) = w addr% B9057 + 0x18fc := by rw [ZesuExec.Fn.Rotate.reg_at hm' 1]; rfl
  replace h1 : m'.reg 1 = _ := h1
  have hsl' := slots_keep hpre (fun j _ => hkeep _) hsl (by decide)
  have hi' := netItems_keep_mem hst.2 hi
  exit_intro
  all_goals dsimp only
  · exact he
  · exact net_call_pre hpre hst.1 hlo hn' hi' (by omega) (by omega) (by omega) h10 h11
      (by unfold RetAligned; rw [h1]; decide)
  all_goals rename_i m'' hpost
  all_goals have hq := net_call_post hpre hst.1 hlo hn' hi' (by omega) (by omega) h10 h11 hpost
  · rw [hq.2.2.2.1, h1]; decide
  · exact netF_mk0 (n' := n) hpre (by rw [hq.2.2.2.1, h1]; decide) hq.1 hlo (.inr hn')
      (slots_call hpre hst.1 hpost hsl' (by decide)) ⟨hq.2.1, hj, hl1, hord0⟩ ⟨hq.2.2.1, trivial⟩
      (regsAre_call hq.2.2.2.2 (by decide) hR')
  · have hb1 := bN_dc (rd := 18) (L := 177) (regsAre_call hq.2.2.2.2 (by decide) hR') (by decide) hpre hlo
    rw [hb0, hb1]; simp only [ltC, AeLessThan.bound]; omega

/-- `B9057+0x18fc`, `lt(items[x], items[y])` true: the pair stays; the network is done. -/
theorem B9057.leaf_18fc_0 : LeafGoal B9057.plan B9057.plan.cuts[19]! (B9057.plan.leaves addr% B9057 + 0x18fc)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, n, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  simp only [nn, if_true, Ph.isInv, Ph.j, Ph.P, Ph.regs, J.val] at hn hsl hP hr1 hr2
  have hn' : RangeN m k D n := hn.resolve_left (by decide)
  obtain ⟨hn4, hn8⟩ := rangeN_bounds hlo hn'
  obtain ⟨hjl, -, -, hjs⟩ := last_facts hn4 hn8
  obtain ⟨hi, hj, hl1, hord0⟩ := hP
  simp only [RegsAre] at hr1
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_ne hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hcd := cond_not_lt2 hlt
  have hb0 := bN_dc (rd := 18) (L := 177) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hkeep := stepF_keep hcom hm' hso rfl hpre (by decide)
  have hR := regs_of_ren (tgt := [(18, .dc), (19, .flag), (25, .carry), (26, .numR)])
    hm' (envF_vars cfg m mh) hr2 (by decide)
  have hi' := netItems_skip hj hcd (netItems_keep_mem hst.2 hi)
  rw [hjs] at hi'
  exit_intro
  all_goals dsimp only
  · exact he
  · exact netF_mk0 (n' := n) hpre he hst.1 hlo (.inl rfl)
      (slotsOk_nj (by decide) (slots_keep hpre (fun j _ => hkeep _) hsl (by decide)))
      (invItems_done hlo hn' hn4 hn8 hi') trivial (regsAre_nj (by decide) hR)
  · have hb1 := bN_dc (rd := 18) (L := 64) hR (by decide) hpre hlo
    rw [hb0, hb1]; omega

/-- `B9057+0x18fc`, `lt(items[x], items[y])` false: the pair is exchanged (`B9057+0x1fc`). -/
theorem B9057.leaf_18fc_1 : LeafGoal B9057.plan B9057.plan.cuts[19]! (B9057.plan.leaves addr% B9057 + 0x18fc)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, n, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  simp only [nn, if_true, Ph.isInv, Ph.j, Ph.P, Ph.regs, J.val] at hn hsl hP hr1 hr2
  have hn' : RangeN m k D n := hn.resolve_left (by decide)
  obtain ⟨hi, hj, hl1, hord0⟩ := hP
  simp only [RegsAre] at hr1
  have hc0 := hc _ List.mem_cons_self
  have hlt := res_eq hr1.1 (by simpa [SBool.eval, Sym.eval, BinOp.eval, envF, entryEnv] using hc0)
  have hcd := cond_lt2 hl1 hord0 hlt
  have hb0 := bN_dc (rd := 18) (L := 177) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hkeep := stepF_keep hcom hm' hso rfl hpre (by decide)
  have hR := regs_of_ren (tgt := [(18, .dc), (19, .flag), (20, .px), (21, .py), (25, .carry), (26, .numR)])
    hm' (envF_vars cfg m mh) hr2 (by decide)
  exit_intro
  all_goals dsimp only
  · exact he
  · exact netF_mk0 (n' := n) hpre he hst.1 hlo (.inr hn')
      (slots_keep hpre (fun j _ => hkeep _) hsl (by decide)) ⟨netItems_keep_mem hst.2 hi, hj, hcd⟩ trivial hR
  · have hb1 := bN_dc (rd := 18) (L := 166) hR (by decide) hpre hlo
    rw [hb0, hb1]; omega

end ZesuExec.Fn.SortBlock.C9057
