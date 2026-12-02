import ZesuExec.Fn.SortBlock.C9057.IpS2Leaves2

/-!
# `sort.block.block__anon_9057`: runs from segment 2's `SIx` (S33 wave 2, W2)

The loop head `B9057+0x55f8` and the comparator return `B9057+0x5664` start in `S2.SIx`: region 0
the frame (writable), region 1 the element `items[indexA]` (read only). A run from there writes
the frame only: `ixRun` gives `Common` and the items kept; `fkeep` a frame byte no write covers;
`u64Keep`/`u64Val` a frame slot kept or written (as `lvU64Keep`/`lvU64Val` of `LvLib.lean` for
`envF`); `tmpOf` the frame's temporary element (`+12856`) copied from region 1.
-/

namespace ZesuExec.Fn.SortBlock.C9057.W2
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

section
variable {m mh m' : Machine} {lS : SState} {rest : List (Word × Nat)}

/-- An environment whose region 0 is the frame. -/
abbrev fE (m mh : Machine) (rest : List (Word × Nat)) : Env := entryEnv mh ((frame cfg m, cfg.fs) :: rest)

theorem fE_base : (fE m mh rest).base 0 = frame cfg m := by simp [fE, entryEnv, Env.base]

theorem fE_size {j : Nat} (hj : j < cfg.fs) : j < (fE m mh rest).size 0 := by
  simpa [fE, entryEnv, Env.size] using hj

/-- A frame byte that no write of the run covers is kept. -/
theorem fkeep (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (fE m mh rest) lS m')
    (hr : 0 < lS.regions.length) {lo hi : Nat}
    (hw : (lS.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ lo) || decide (hi ≤ x.off)) = true)
    {j : Nat} (hj : j < cfg.fs) (hlo : lo ≤ j) (hhi : j < hi) :
    m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
  rw [← fE_base (mh := mh) (rest := rest), hm.mem 0 j hr (fE_size hj)]
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by
    have := List.all_eq_true.mp hw x hx
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    simp only [Write.covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
    omega]
  simp [Env.byte0, fE, entryEnv, Env.base, hb]

theorem u64Keep (hm : Match (fE m mh rest) lS m') (hr : 0 < lS.regions.length)
    {off : Nat} {v : Word} (hk : C10553.slotR 0 off lS.mem = .keep) (hfs : off + 8 ≤ 13104)
    (h : FrameU64 mh (frame cfg m) off v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  rw [← fE_base (mh := mh) (rest := rest), hm.mem 0 (off + t) hr (fE_size (by rw [cfg_fs]; omega)),
    C10553.slotR_keep hk ht]
  simp only [Env.byte0, fE, entryEnv, List.getD_cons_zero]
  rw [h t ht]; rfl

theorem u64Val (hm : Match (fE m mh rest) lS m') (hr : 0 < lS.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : C10553.slotR 0 off lS.mem = .val sv)
    (hfs : off + 8 ≤ 13104) (hv : sv.eval (fE m mh rest) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  rw [← fE_base (mh := mh) (rest := rest), hm.mem 0 (off + t) hr (fE_size (by rw [cfg_fs]; omega)),
    C10553.slotR_val hsl ht, hv]

/-- Slots the run does not write, kept. -/
theorem slotsKeep (hm : Match (fE m mh rest) lS m') (hr : 0 < lS.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => lvKeepB lS.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨hk1, hk2⟩ := hk
    simp only [lvKeepB, Bool.and_eq_true, decide_eq_true_eq] at hk1
    obtain ⟨hk1, hfs⟩ := hk1
    have hsl : C10553.slotR 0 o lS.mem = .keep := by split at hk1 <;> simp_all
    exact ⟨u64Keep hm hr hsl hfs h1, slotsKeep hm hr hk2 h2⟩

/-- A slot read through region 0. -/
theorem slotRd {L : List (Nat × Word)} (hsl : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hin : (off, v) ∈ L) : (Sym.init 0 off 8).eval (fE m mh rest) = v :=
  C10553.init_frame (fun _ => by simp [Env.byte0, fE, entryEnv]) (SlotsAre.get hsl hin)

/-- The cache, kept by a run writing the frame below `392` and from `12680` on only. -/
theorem cacheKeep (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (fE m mh rest) lS m')
    (hr : 0 < lS.regions.length)
    (hw : (lS.mem.all fun x => x.r != 0 || decide (x.off + x.n ≤ 392) || decide (12680 ≤ x.off)) = true)
    {Ch : Nat → Nat → Byte} (hC : CacheIs m mh Ch) : CacheIs m m' Ch :=
  hC.keep fun e he o ho => by
    simp only [cfgE] at ho
    rw [cbase, add_w_add]
    exact fkeep h hc hm hr hw (by rw [cfg_fs, cfgE]; omega) (by rw [cfgE]; omega) (by rw [cfgE]; omega)

/-- The frame's temporary element (`+12856`) copied from region 1, `items[p]`. -/
theorem tmpOf {b : Word} {p : Nat} {G : Nat → Nat → Byte} (hm : Match (fE m mh [(b, 24)]) lS m')
    (hr : 0 < lS.regions.length) (hb : b = ip m p) (hp : p < len m)
    (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (h0 : C10553.slotR 0 12856 lS.mem = .val (.init 1 0 8))
    (h1 : C10553.slotR 0 12864 lS.mem = .val (.init 1 8 8))
    (h2 : C10553.slotR 0 12872 lS.mem = .val (.init 1 16 8)) : S2.Tmp2 m m' G p := by
  have key : ∀ k < 3, ∀ t < 8, m'.mem (frame cfg m + w (12856 + 8 * k + t)) = some (G p (8 * k + t)) := by
    intro k hk t ht
    have hv : C10553.slotR 0 (12856 + 8 * k) lS.mem = .val (.init 1 (8 * k) 8) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    rw [← fE_base (mh := mh) (rest := [(b, 24)]),
      hm.mem 0 _ hr (fE_size (by rw [cfg_fs]; omega)), C10553.slotR_val hv ht, byteOf_init8' ht]
    simp only [Env.byte0, fE, entryEnv, List.getD_cons_succ, List.getD_cons_zero, hb, ip]
    rw [add_w_add, show 24 * p + (8 * k + t) = cfg.E * p + (8 * k + t) by rw [cfgE],
      hs p hp _ (by rw [cfgE]; omega)]
    rfl
  intro e he o ho
  obtain rfl : e = 0 := by omega
  simp only [cfgE] at ho
  have := key (o / 8) (by omega) (o % 8) (Nat.mod_lt _ (by decide))
  rw [show 12856 + 8 * (o / 8) + o % 8 = 12856 + o by omega,
    show 8 * (o / 8) + o % 8 = o by omega] at this
  rw [add_w_add, show cfg.E * 0 + o = o by simp]; exact this

end

section
variable {m mh m' : Machine} {lS : SState} {off : Machine → Word} {X : Sym}

theorem inW_ix {a : Word} (h : InWritable (S2.envIx off m mh) (S2.SIx X) a) :
    ∃ j < cfg.fs, a = frame cfg m + w j := by
  obtain ⟨r, R, j, hR, hw, hj, rfl⟩ := h
  rcases r with _ | _ | r
  · exact ⟨j, by simpa [S2.envIx, entryEnv, Env.size] using hj, by simp [S2.envIx, entryEnv, Env.base]⟩
  · simp [S2.SIx, entryState, elemR] at hR; subst hR; simp at hw
  · simp [S2.SIx, entryState] at hR

/-- A run from `S2.SIx` writing no saved slot: `Common`, the items kept. -/
theorem ixRun (h : Pre cfg m) (hc : Common cfg m mh) (hm : Match (S2.envIx off m mh) lS m')
    (hso : SameOutside (InWritable (S2.envIx off m mh) (S2.SIx X)) mh m') (hr : 0 < lS.regions.length)
    (hkeep : noCover lS.mem 0 (savedOffs cfg) = true)
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) :
    Common cfg m m' ∧ ∀ e < len m, ∀ o < cfg.E,
      m'.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  have hfs := cfg.fs_le
  have hb : (S2.envIx off m mh).base 0 = frame cfg m := by simp [S2.envIx, entryEnv, Env.base]
  have hsz : ∀ j, j < cfg.fs → j < (S2.envIx off m mh).size 0 := fun j hj => by
    simpa [S2.envIx, entryEnv, Env.size] using hj
  have hs : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb]; unfold frame; exact ofInt_cancel _ _
  have hkept : ∀ j ∈ savedOffs cfg, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have hjl := savedOffs_lt cfg j hj
    have hmj := hm.mem 0 j hr (hsz j hjl)
    rw [hb, memByte_noCover hkeep hj] at hmj
    rw [hmj]
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (el_frame h hc hjl)
    simp [Env.byte0, S2.envIx, entryEnv, hb']
  have outF : ∀ a, (∀ j < cfg.fs, a ≠ frame cfg m + w j) → m'.mem a = mh.mem a := fun a ha =>
    hso a fun hw => by obtain ⟨j, hj, rfl⟩ := inW_ix hw; exact ha j hj rfl
  refine ⟨common_frame h hc (fun a hne => ?_) (fun j hj => ?_) hs.1 hs.2,
    fun e he o ho => outF _ fun j hj => items_not_frame h he ho hj⟩
  · by_cases hw : InWritable (S2.envIx off m mh) (S2.SIx X) a
    · obtain ⟨j, hj, rfl⟩ := inW_ix hw
      exact .inl ⟨j, hj, rfl, fun hs' => hne (hkept j hs')⟩
    · exact absurd (hso a hw) hne
  · have hmj := hm.mem 0 j hr (hsz j hj)
    rw [hb] at hmj; rw [hmj]; rfl

end

end ZesuExec.Fn.SortBlock.C9057.W2
