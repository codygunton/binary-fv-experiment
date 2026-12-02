import ZesuExec.Fn.SortBlock.C9057.Plan
import ZesuExec.Fn.SortBlock.C10553.PwLeaves
import ZesuExec.Vc.Tactics

/-!
# `sort.block.block__anon_9057`: the merge levels' leaf library (programme plan S28)

This copy's versions of the frame lemmas of `C10553/LvLeaves.lean` and `C10553/PwLeaves.lean`
(stated over 10553's `cfg` there): a run from `SF` keeps `sp`, `s0` (`lvSpS0`), its frame
slots untouched by the writes (`lvSlotsKeep`), a written slot (`lvU64Val`), a run that writes
no memory (`lvStepNil`), the items kept (`lvItems_same`) and `Sorts` from the last level
(`lvSorts`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

/-- Slot `off` untouched by the writes, inside the frame. -/
def lvKeepB (ws : List Write) (off : Nat) : Bool :=
  (match C10553.slotR 0 off ws with | .keep => true | _ => false) && decide (off + 8 ≤ 13104)

section
variable {m mh m' : Machine} {ss : SState}

theorem lvU64Keep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {v : Word} (hk : lvKeepB ss.mem off = true) (h : FrameU64 mh (frame cfg m) off v) :
    FrameU64 m' (frame cfg m) off v := by
  simp only [lvKeepB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hfs⟩ := hk
  have hsl : C10553.slotR 0 off ss.mem = .keep := by split at hk <;> simp_all
  intro t ht
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  have hb0 : ∀ x, (envF cfg m mh).byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envF, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_keep hsl ht, hb0, h t ht]
  rfl

theorem lvSlotsKeep (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => lvKeepB ss.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ⟨lvU64Keep hm hr hk.1 h1, lvSlotsKeep hm hr hk.2 h2⟩

theorem lvU64Val (hm : Match (envF cfg m mh) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : C10553.slotR 0 off ss.mem = .val sv)
    (hfs : off + 8 ≤ 13104) (hv : sv.eval (envF cfg m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  rw [← hb, hm.mem 0 (off + t) hr (by simp [envF, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_val hsl ht, hv]

/-- `sp` and `s0` kept by a run from `SF`. -/
theorem lvSpS0 {lS : SState} (hc : Common cfg m mh) (hm : Match (envF cfg m mh) lS m')
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) :
    m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
  have hb : (envF cfg m mh).base 0 = frame cfg m := by simp [envF, entryEnv, Env.base]
  obtain ⟨-, hs2, hs8, -⟩ := hc
  constructor
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb, hs2]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [h8, hs8]; simp only [Sym.eval, hb]; unfold frame; exact ofInt_cancel _ _

/-- A run from `SF` writing the frame only, not its saved slots: `Common`, the items kept. -/
theorem lvStepF {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envF cfg m mh) lS m')
    (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hchk : lS.regions.length = 1 ∧ noCover lS.mem 0 (savedOffs cfg) = true ∧
      lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 cfg.fs) :
    Common cfg m m' ∧ ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  obtain ⟨hr, hk, h2, h8⟩ := hchk
  have hs := lvSpS0 hc hm h2 h8
  have := stepF h hc hm hso hr hk hs.1 hs.2
  exact ⟨this.1, fun e he o ho => this.2 _ fun j hj => items_not_frame h he ho hj⟩

/-- A run from `SF` that writes no memory: every byte kept. -/
theorem lvStepNil {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envF cfg m mh) lS m') (hso : SameOutside (InWritable (envF cfg m mh) (SF cfg)) mh m')
    (hw : lS.mem = []) (hr : 0 < lS.regions.length) : ∀ a, m'.mem a = mh.mem a := by
  intro a
  by_cases hw' : InWritable (envF cfg m mh) (SF cfg) a
  · obtain ⟨j, hj, rfl⟩ := inW_F hw'
    rw [show frame cfg m = (envF cfg m mh).base 0 by simp [envF, entryEnv, Env.base],
      hm.mem 0 j hr (by simpa [envF, entryEnv, Env.size] using hj), hw]
    simp only [memByte, List.find?_nil, Env.byte0, envF, entryEnv, Env.base, List.getD_cons_zero]
    have := hc.2.2.2.2.1 (cfg.stack - cfg.fs + j) (by have := cfg.fs_le; omega)
    rw [← frame_eq_low h hj] at this
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp this
    simp [hb']
  · exact hso a hw'

/-- The items kept by a run that keeps the items' bytes. -/
theorem lvItems_keep {g D : Nat}
    (hall : ∀ e < len m, ∀ o < cfg.E, m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)))
    (h : LvItems m mh g D) : LvItems m m' g D := by
  obtain ⟨Gc, hi, hs⟩ := h; exact ⟨Gc, hi, hs.keep fun e he o ho => hall e he o ho⟩

theorem lvItems_same {g D : Nat} (hall : ∀ a, m'.mem a = mh.mem a) (h : LvItems m mh g D) :
    LvItems m m' g D := lvItems_keep (fun _ _ _ _ => hall _) h

/-- `Sorts` from the levels' invariant at `g = D`. -/
theorem lvSorts {D : Nat} (hR : len m % D < D) (h : LvItems m mh D D) : Sorts m mh := by
  obtain ⟨Gc, hi, hs⟩ := h
  have := minv_done hR hi
  have hr : ∀ G : Nat → Nat → Byte, rowsAt cfg.E G 0 (len m) = rows cfg.E G (len m) := fun G => by
    simp [rowsAt, rows]
  have e : D * (len m / D) + len m % D = len m := Nat.div_add_mod _ _
  rw [e, hr, hr] at this
  exact ⟨Gc, hs, this⟩

/-- A frame slot read: `init 0 off 8` is the slot's word. -/
theorem lvSlot {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 0 off 8).eval (envF cfg m mh) = v :=
  C10553.init_frame (fun _ => rfl) (SlotsAre.get hsl hin)

end

/-! ## Words of `nextLevel` (bounds of this copy: `24 · len < 2^32`) -/

theorem lvLen {m : Machine} (h : Pre cfg m) : len m < 2 ^ 28 := by
  have := h.2.2.2.1; simp only [cfgE] at this; omega

/-- `decimal_step` of the next level: `(s << 1) | !(2r < D)` (`C10553.lv_S2` with `2^28`). -/
theorem lvS2 {S R D g : Nat} (hR : R < D) (hD : D < 2 ^ 26) (hs : decAt S R D g < 2 ^ 28) :
    w (decAt S R D g) <<< ((BitVec.ofNat 64 1).toNat % 64) |||
      ((if (w (numAt R D g) <<< ((BitVec.ofNat 64 1).toNat % 64)).ult (w D) then 1 else 0) ^^^ 1) =
      w (decAt S R D (2 * g)) := by
  have hn := numAt_lt (R := R) (by omega : 0 < D) g
  rw [C10553.shl1, C10553.shl1, (decAt_grp (S := S) (g := g) hR).1]
  by_cases h : 2 * numAt R D g < D
  · have e : (w (2 * numAt R D g)).ult (w D) = true := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    rw [e, if_pos h, if_pos rfl, Nat.add_zero]
    simp
  · have e : (w (2 * numAt R D g)).ult (w D) = false := by
      simp only [BitVec.ult, w, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    rw [e, if_neg h, if_neg (by decide), show ((0 : Word) ^^^ 1) = 1#64 by decide]
    exact C10553.or_one_even _

section
variable {m : Machine} {g D : Nat}

theorem lvToNat (h : LvOk m g D) (hl : len m < 2 ^ 28) : (w (lS m D g)).toNat = lS m D g := by
  have := C10553.lS_bounds h; simp only [w, BitVec.toNat_ofNat]; omega

theorem lvLog2 (h : LvOk m g D) (hl : len m < 2 ^ 28) : Nat.log2 (lS m D g) < 28 :=
  (Nat.log2_lt (by have := C10553.lS_bounds h; omega)).2 (by have := C10553.lS_bounds h; omega)

/-- `decimal_step` read off slot 112. -/
theorem lvSlS {mh : Machine} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hm : (112, w (lS m D g)) ∈ L) (hlv : LvOk m g D) (hl : len m < 2 ^ 28) : slS m mh = lS m D g := by
  unfold slS; rw [MergeInPlace.u64_frame (SlotsAre.get hs hm), lvToNat hlv hl]

end

end ZesuExec.Fn.SortBlock.C9057
