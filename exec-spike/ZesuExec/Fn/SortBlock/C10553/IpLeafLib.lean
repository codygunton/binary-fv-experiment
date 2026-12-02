import ZesuExec.Fn.SortBlock.C10553.Ip4Lib
import ZesuExec.Fn.SortBlock.IpRollMergeStep

/-!
# `sort.block.block__anon_10553`: the in-place branch's shared leaf library (S28 sitting 11)

Lemmas the P1–P3 leaves share (`Ip1Leaves*`, `Ip3Leaves*` import this file):

* bounds of a rolling state and of the final merge (`roll_bounds`, `fin_bounds`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy leBy Inv MergeOf Sorted)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

/-! ## Bounds -/

/-- The bounds of a rolling state: `a ≤ la`, `la + ll ≤ e`, `buffer2` below `a`, and `buffer2`
holds `lastA` when `ll > 512`. -/
theorem roll_bounds {E : Nat} {key : List Byte → List Byte} {Gp G1 Ch G : Nat → Nat → Byte}
    {P : RPar} {lr lbl bAe ix : Nat} (hI : RollInv E key Gp G1 P Ch G lr lbl bAe ix)
    (hok : PairOk E key Gp G1 P) :
    P.a ≤ P.la lr bAe ix ∧ P.la lr bAe ix + P.ll ix ≤ P.e ∧ P.b2e ≤ P.a ∧
      (512 < P.ll ix → P.b2s + P.ll ix ≤ P.b2e) := by
  obtain ⟨⟨hK, -, -, -, hlr, hbe, hpos⟩, -, ⟨-, hL⟩, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2e, -⟩ := hok
  refine ⟨?_, ?_, h2e, fun h5 => ?_⟩
  · simp only [RPar.la]; omega
  · simp only [RPar.bs] at hpos; omega
  · have := (hL h5).2.1; omega

section
variable {m mh : Machine} {x : Vars}

/-- The pair's bounds inside the final merge. -/
theorem fin_bounds {F : (Nat → Nat → Byte) → (Nat → Nat → Byte) → (Nat → Nat → Byte) →
    (Nat → Nat → Byte) → (Nat → Nat → Byte) → Prop}
    (hlv : LvOk m (x 0) (x 1)) (hip : IpOk m (x 0) (x 1) (x 3) (x 2)) (h : XFin m mh x F) :
    xe m x ≤ len m ∧ xa m x ≤ xla m x ∧ xla m x + xll m x ≤ xe m x ∧ (xP m x).b2e ≤ xa m x ∧
      (512 < xll m x → xb2s m x + xll m x ≤ (xP m x).b2e) := by
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, ⟨-, -, hok⟩, -, -, hI, -, -⟩ := h
  exact ⟨(pair_bounds hlv hip.2.2).2.2.1, roll_bounds hI hok⟩

end

/-! ## One byte of a byte-swap loop (`SBK`) -/

/-- The byte swap's two stores, region 0's newest (`Rotate.swapW` has region 1's newest). -/
def swapWr : List Write := [⟨0, 0, 1, .init 1 0 1⟩, ⟨1, 0, 1, .init 0 0 1⟩]

section
variable {m mh m' : Machine} {lS : SState}

theorem inW_BK {r0 r1 : Nat} {k0 k1 : Option Nat} {a : Word}
    (h : InWritable (envBK cfg r0 k0 r1 k1 m mh) (SBK cfg r0 k0 r1 k1) a) :
    a = bkAddr mh r0 k0 ∨ a = bkAddr mh r1 k1 ∨ ∃ j < cfg.fs, a = frame cfg m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have h00 : BitVec.ofNat 64 0 = 0#64 := rfl
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | rfl | hr
  · have : j = 0 := by simp [envBK, entryEnv, Env.size] at hj; omega
    subst this; left; simp [envBK, entryEnv, Env.base, h00]
  · have : j = 0 := by simp [envBK, entryEnv, Env.size] at hj; omega
    subst this; right; left; simp [envBK, entryEnv, Env.base, h00]
  · right; right
    exact ⟨j, by simpa [envBK, entryEnv, Env.size] using hj, by simp [envBK, entryEnv, Env.base, w]⟩
  · simp [SBK, entryState, List.getElem?_eq_none (show [byteR, byteR, frameR cfg].length ≤ r by simp; omega)] at hR

/-- One byte of the exchange of items `a`, `b` at byte `k` in a byte loop (`SBK`; either store
order): the items move to `xchB a b (k+1)`, `Common` holds, memory off the items is kept. -/
theorem stepBK {r0 r1 : Nat} {k0 k1 : Option Nat} {a b k : Nat} {G : Nat → Nat → Byte}
    (h : Pre cfg m) (hc : Common cfg m mh) (ha : a < len m) (hb : b < len m) (hab : a ≠ b)
    (hk : k < cfg.E) (hs : SliceIs cfg.E (len m) (ptr m) mh (xchB a b k G))
    (hx : bkAddr mh r0 k0 = ptr m + w (cfg.E * a + k)) (hy : bkAddr mh r1 k1 = ptr m + w (cfg.E * b + k))
    (hm : Match (envBK cfg r0 k0 r1 k1 m mh) lS m') (hr : lS.regions.length = 3)
    (hw : lS.mem = Rotate.swapW ∨ lS.mem = swapWr)
    (hso : SameOutside (InWritable (envBK cfg r0 k0 r1 k1 m mh) (SBK cfg r0 k0 r1 k1)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (xchB a b (k + 1) G) ∧
      (∀ x, ¬ InRange (ptr m) (cfg.E * len m) x → m'.mem x = mh.mem x) := by
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hpres := hc.2.2.2.2.1
  have h00 : BitVec.ofNat 64 0 = 0#64 := rfl
  have hbt : ∀ b : Byte, byteOf (Machine.ofBytesLE [b]) 0 = b := fun b =>
    byteOf_ofBytesLE [b] (by simp) 0 (by simp)
  have m0 := hm.mem 0 0 (by omega) (by simp [envBK, entryEnv, Env.size])
  have m1 := hm.mem 1 0 (by omega) (by simp [envBK, entryEnv, Env.size])
  have e0 : m'.mem (bkAddr mh r0 k0) = some ((mh.mem (bkAddr mh r1 k1)).getD 0) := by
    rcases hw with hw | hw <;> rw [hw] at m0 <;>
      simpa [memByte, Rotate.swapW, swapWr, Write.covers, Sym.eval, byteList, hbt, envBK, entryEnv,
        Env.base, Env.byte0, h00] using m0
  have e1 : m'.mem (bkAddr mh r1 k1) = some ((mh.mem (bkAddr mh r0 k0)).getD 0) := by
    rcases hw with hw | hw <;> rw [hw] at m1 <;>
      simpa [memByte, Rotate.swapW, swapWr, Write.covers, Sym.eval, byteList, hbt, envBK, entryEnv,
        Env.base, Env.byte0, h00] using m1
  have hfr : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simpa [envBK, entryEnv, Env.size] using hj)
    have hn : memByte (envBK cfg r0 k0 r1 k1 m mh) lS.mem 2 j = (envBK cfg r0 k0 r1 k1 m mh).byte0 2 j := by
      rcases hw with hw | hw <;> rw [hw] <;> simp [memByte, Rotate.swapW, swapWr, Write.covers]
    have hb2 : (envBK cfg r0 k0 r1 k1 m mh).base 2 = frame cfg m := by simp [envBK, entryEnv, Env.base]
    rw [hn, hb2] at this
    have hs' := hpres (cfg.stack - cfg.fs + j) (by omega)
    rw [← frame_eq_low h hj] at hs'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs'
    have hw' : w j = BitVec.ofNat 64 j := rfl
    rw [hw'] at hv ⊢
    rw [this, hv]
    simp [Env.byte0, envBK, entryEnv, hv]
  have hrest : ∀ x, x ≠ ptr m + w (cfg.E * a + k) → x ≠ ptr m + w (cfg.E * b + k) →
      m'.mem x = mh.mem x := by
    intro x h1 h2'
    by_cases hW : InWritable (envBK cfg r0 k0 r1 k1 m mh) (SBK cfg r0 k0 r1 k1) x
    · rcases inW_BK hW with rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd hx h1
      · exact absurd hy h2'
      · exact hfr j hj
    · exact hso x hW
  have ea := hs a ha k hk
  have eb := hs b hb k hk
  have hout : ∀ x, ¬ InRange (ptr m) (cfg.E * len m) x → m'.mem x = mh.mem x := by
    intro x hx'
    apply hrest
    · rintro rfl; exact hx' (in_items h ha hk)
    · rintro rfl; exact hx' (in_items h hb hk)
  refine ⟨common_items h hc hout h2 h8, ?_, hout⟩
  refine slice_xchB_succ hfit hs ha hb hab hk ?_ ?_ ?_
  · rw [← hx, e0, hy, eb]; rfl
  · rw [← hy, e1, hx, ea]; rfl
  · intro e he o ho h1 h2'
    apply hrest
    · exact Rotate.addr_ne hfit he ha ho hk h1
    · exact Rotate.addr_ne hfit he hb ho hk h2'

end

/-! ## A frame element (`memcpy` into the frame, the comparator on it) -/

section
variable {m mh m'' : Machine}

/-- The frame element at offset `off` holds row `e` of `G` (`ValIs` is `off = 54272`, `TmpIs`
`off = 54168`, P1's search copy `off = 53752`). -/
abbrev FrIs (m mh : Machine) (off : Nat) (G : Nat → Nat → Byte) (e : Nat) : Prop :=
  SliceIs cfg.E 1 (frame cfg m + w off) mh fun _ o => G e o

/-- Some contents of the frame element at `off`. -/
theorem fr_any (h : Pre cfg m) (hc : Common cfg m mh) {off : Nat} (hoff : off + 104 ≤ cfg.fs) :
    ∃ Gv : Nat → Nat → Byte, SliceIs cfg.E 1 (frame cfg m + w off) mh Gv := by
  refine ⟨fun e o => (mh.mem (frame cfg m + w off + w (cfg.E * e + o))).getD 0, fun e he o ho => ?_⟩
  obtain rfl : e = 0 := by omega
  have hp : (mh.mem (frame cfg m + w off + w (cfg.E * 0 + o))).isSome := by
    rw [add_w_add, frame_eq_low h (by simp only [cfgE] at *; omega)]
    exact hc.2.2.2.2.1 _ (by have := cfg.fs_le; simp only [cfgE] at *; omega)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  simp only [hb, Option.getD_some]

/-- `memcpy` of item `e` into the frame element at `off` (below `0xd5a8`, the cache's end): the
frame off `[off, off + 104)` and the registers are kept. -/
theorem cpy_fr {off : Nat} (hoff : off + 104 ≤ 0xd5a8) (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : ziskMemcpy mh = some m'') {G : Nat → Nat → Byte} (hI : ItIs m mh G) {e : Nat}
    (he : e < len m) (h10 : mh.reg 10 = frame cfg m + w off) (h11 : mh.reg 11 = ip m e)
    (h12 : mh.reg 12 = w 104) :
    Common cfg m m'' ∧ ItIs m m'' G ∧ FrIs m m'' off G e ∧
      (∀ j < cfg.fs, (j < off ∨ off + 104 ≤ j) →
        m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      (∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ off)) = true →
        SlotsAre mh (frame cfg m) L → SlotsAre m'' (frame cfg m) L) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hoff' : off + 104 ≤ cfg.fs := by rw [cfg_fs]; omega
  have hv0 : (frame cfg m + w off).toNat = (frame cfg m).toNat + off := frame_addr h (by omega)
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  obtain ⟨Gv, hV⟩ := fr_any h hc hoff'
  have hfitI : (ptr m).toNat + 104 * len m < 2 ^ 64 := by simpa [cfgE] using hfit
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd; simp only at hd
  have hvn : ∀ x, InRange (frame cfg m + w off) (104 * 1) x → ¬ InRange scratch 8 x := fun x hx =>
    stack_not_scratch h (by unfold InRange at *; simp only [cfg_fs, cfg_stack] at *; omega)
  obtain ⟨hV', hI'⟩ := cpy_slices hp hV hI (d := 0) (s := e) (n := 1)
    (by rw [h10]; simp) (by rw [h11]) (by rw [h12]) (by omega) (by omega)
    (by simp only [cfg_fs] at *; omega) hfitI
    (by simp only [cfg_fs, cfg_stack, cfgE] at *; omega) hvn (items_nscr h)
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      ∃ j, off ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j ∧ j < off + 104 := by
    intro x hx
    rw [h10, h12] at hx
    unfold InRange at hx
    rw [hv0, show (w 104).toNat = 104 from rfl] at hx
    refine ⟨x.toNat - (frame cfg m).toNat, by omega, by omega, ?_, by omega⟩
    apply BitVec.eq_of_toNat_eq
    rw [frame_addr h (by omega)]; omega
  refine ⟨common_cpy h hc hp fun x hx => .inr (by
      obtain ⟨j, -, h2, rfl, h4⟩ := hdst x hx
      unfold InRange; rw [frame_addr h h2]; omega), hI',
    hV'.congr fun e' he' o ho => by obtain rfl : e' = 0 := by omega
                                    simp [cpyG],
    fun j hj hj' => ?_,
    fun hL hs => slots_cpy (lo := off) h hp (fun x hx => .inr (by
      obtain ⟨j, h1, h2, h3, -⟩ := hdst x hx; exact ⟨j, h1, h2, h3⟩)) hs hL (by omega),
    memcpy_reg hp⟩
  have hst := frame_in_stack h hj
  refine cpy_keep h hp (.inr hst) fun hx => ?_
  obtain ⟨j', h1, h2, he', h4⟩ := hdst _ hx
  have := congrArg BitVec.toNat he'
  rw [frame_addr h hj, frame_addr h h2] at this; omega

/-- A frame element kept by a step that keeps the frame bytes outside `[lo, hi)`. -/
theorem fr_keep {off lo hi : Nat} (hoff : off + 104 ≤ cfg.fs) (hd : off + 104 ≤ lo ∨ hi ≤ off)
    {m' : Machine} (hk : ∀ j < cfg.fs, (j < lo ∨ hi ≤ j) →
      m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    {G : Nat → Nat → Byte} {e : Nat} (hv : FrIs m mh off G e) : FrIs m m' off G e :=
  hv.keep fun e' he' o ho => by
    obtain rfl : e' = 0 := by omega
    rw [add_w_add]
    exact hk _ (by simp only [cfgE] at *; omega) (by simp only [cfgE] at *; omega)

/-- The comparator's `Pre` on the frame element at `off` (`a0`) and item `e` (`a1`). -/
theorem callFV_pre {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G : Nat → Nat → Byte} (hI : ItIs m mh G) {e : Nat} (he : e < len m)
    (ha0 : mh.reg 10 = frame cfg m + w off) (ha1 : mh.reg 11 = ip m e)
    (hra : RetAligned mh) : BaLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfit := pre_hfit h
  have hfs := cfg.fs_le
  have hdj := h.2.2.2.2.2.2.1
  unfold Disjoint at hdj; simp only at hdj
  have t1 : (ip m e + w 80).toNat = (ptr m).toNat + 104 * e + 80 := by
    rw [add_w_add]; have := field_toNat h he (j := 80) (by decide); rw [cfgE] at this; omega
  have t0 : (frame cfg m + w off + w 80).toNat = (frame cfg m).toNat + off + 80 := by
    rw [add_w_add, frame_addr h (by omega)]; omega
  refine call_pre_gen h hc ha0 ha1 t0 t1 (field_ok_frame h hc (by omega))
    (by have := field_ok h hI he; rwa [cfgE] at this) ?_ ?_ ?_ hra
  all_goals simp only [cfg_fs, cfg_stack, cfgE] at *; omega

/-- After the comparator on the frame element at `off` (`a0`) and item `e` (`a1`). -/
theorem callFV_post {off : Nat} (hoff : off + 104 ≤ cfg.fs) (h : Pre cfg m) (hc : Common cfg m mh)
    {G Gv : Nat → Nat → Byte} (hI : ItIs m mh G) {e ev : Nat} (he : e < len m)
    (hv : FrIs m mh off Gv ev)
    (ha0 : mh.reg 10 = frame cfg m + w off) (ha1 : mh.reg 11 = ip m e)
    (hp : BaLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ ItIs m m'' G ∧ FrIs m m'' off Gv ev ∧
      m''.reg 10 = BaLessThan.res (ltBy cfg.key (row cfg.E Gv ev) (row cfg.E G e)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ ∀ i ∈ calleeSaved, m''.reg i = mh.reg i := by
  have hfs := cfg.fs_le
  have hq := call_post_gen h hc hp
  refine ⟨hq.1, hI.keep fun e' he' o ho => hq.2.1 _ (fun hx => items_not_stack h (in_items h he' ho)
      (in_low_208 hx)), hv.keep fun e' he' o ho => hq.2.1 _ (fun hx => ?_), ?_, hq.2.2.2.1,
    hq.2.2.2.2⟩
  · obtain rfl : e' = 0 := by omega
    rw [add_w_add] at hx
    exact frame_off_call h (by simp only [cfgE] at *; omega) hx
  · rw [hq.2.2.1, ha0, ha1]
    have k1 := key_at hI he
    have k2 := key_at hv (show 0 < 1 by decide)
    rw [show ip m e = ptr m + w (cfg.E * e) by rw [cfgE]]
    rw [k1, show frame cfg m + w off = frame cfg m + w off + w (cfg.E * 0) by simp, k2]
    rfl

end

/-! ## P2's `pull` loop head (`SPl`: `pull[a]` at `a2`, the frame below `pull`) -/

section
variable {m mh m' : Machine} {lS : SState} {a : Nat}

/-- The saved registers' slots lie above `pull`. -/
theorem savedOffs_hi (j : Nat) (hj : j ∈ savedOffs cfg) : 53752 ≤ j := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range] at hj
  obtain ⟨s, hs, t, ht, rfl⟩ := hj
  simp at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem inW_Pl (h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a)) {x : Word}
    (h : InWritable (envPl m mh) SPl x) : ∃ j < 53672 + 40 * a + 40, x = frame cfg m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  rcases (show r = 0 ∨ r = 1 ∨ 2 ≤ r by omega) with rfl | rfl | hr
  · have hj' : j < 40 := by simpa [envPl, entryEnv, Env.size] using hj
    refine ⟨53672 + 40 * a + j, by omega, ?_⟩
    simp only [envPl, entryEnv, Env.base, List.getD_cons_zero, h12]
    rw [show BitVec.ofNat 64 j = w j from rfl, add_w_add]
  · have hj' : j < 53672 := by simpa [envPl, entryEnv, Env.size] using hj
    exact ⟨j, by omega, by simp [envPl, entryEnv, Env.base, w]⟩
  · simp [SPl, entryState, List.getElem?_eq_none (show [pullR, frameLoR].length ≤ r by simp; omega)] at hR

/-- A run from `SPl` (`a ≤ 1`): `Common`, memory off the frame's first 53752 bytes kept. -/
theorem stepPl (h : Pre cfg m) (hc : Common cfg m mh) (ha : a ≤ 1)
    (h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a))
    (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    (hso : SameOutside (InWritable (envPl m mh) SPl) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common cfg m m' ∧ (∀ x, ¬ (∃ j < 53752, x = frame cfg m + w j) → m'.mem x = mh.mem x) := by
  have hfs := cfg.fs_le
  have hout : ∀ x, ¬ (∃ j < 53752, x = frame cfg m + w j) → m'.mem x = mh.mem x :=
    fun x hx => hso x fun hw => hx (by
      obtain ⟨j, hj, he⟩ := inW_Pl h12 hw; exact ⟨j, by omega, he⟩)
  refine ⟨common_frame h hc (fun x hne => ?_) (fun j hj => ?_) h2 h8, hout⟩
  · by_cases hf : ∃ j < 53752, x = frame cfg m + w j
    · obtain ⟨j, hj, rfl⟩ := hf
      exact .inl ⟨j, by simp only [cfg_fs]; omega, rfl, fun hs => by have := savedOffs_hi j hs; omega⟩
    · exact absurd (hout x hf) hne
  · by_cases hw : InWritable (envPl m mh) SPl (frame cfg m + w j)
    · obtain ⟨r, R, j', hR, -, hj', he⟩ := hw
      have hr' : r < 2 := by
        rcases Nat.lt_or_ge r 2 with h' | h'
        · exact h'
        · simp [SPl, entryState, List.getElem?_eq_none (show [pullR, frameLoR].length ≤ r by simp; omega)] at hR
      rw [he, hm.mem r j' (by omega) hj']; rfl
    · rw [hso _ hw, frame_eq_low h hj]; exact hc.2.2.2.2.1 _ (by simp only [cfg_fs, cfg_stack] at *; omega)

/-- A frame slot below `pull` written by a run from `SPl`. -/
theorem plU64_val1 (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {sv : Sym} {v : Word} (hsl : slotR 1 off lS.mem = .val sv) (hfs : off + 8 ≤ 53672)
    (hv : sv.eval (envPl m mh) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  rw [← hb, hm.mem 1 (off + t) (by omega) (by simp [envPl, entryEnv, Env.size]; omega),
    slotR_val hsl ht, hv]

/-- A frame slot below `pull` kept by a run from `SPl`. -/
theorem plU64_keep1 (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {v : Word} (hsl : slotR 1 off lS.mem = .keep) (hfs : off + 8 ≤ 53672)
    (h : FrameU64 mh (frame cfg m) off v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (envPl m mh).base 1 = frame cfg m := by simp [envPl, entryEnv, Env.base]
  have hb0 : ∀ x, (envPl m mh).byte0 1 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 1 (off + t) (by omega) (by simp [envPl, entryEnv, Env.size]; omega),
    slotR_keep hsl ht, hb0, h t ht]
  rfl

/-- A field of `pull[a]` written by a run from `SPl`. -/
theorem plU64_val0 (h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a))
    (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {sv : Sym} {v : Word} (hsl : slotR 0 off lS.mem = .val sv) (hfs : off + 8 ≤ 40)
    (hv : sv.eval (envPl m mh) = v) : FrameU64 m' (frame cfg m) (53672 + 40 * a + off) v := by
  intro t ht
  have hb : (envPl m mh).base 0 = frame cfg m + w (53672 + 40 * a) := by
    simp [envPl, entryEnv, Env.base, h12]
  have := hm.mem 0 (off + t) (by omega) (by simp [envPl, entryEnv, Env.size]; omega)
  rw [hb, show BitVec.ofNat 64 (off + t) = w (off + t) from rfl, add_w_add,
    slotR_val hsl ht, hv] at this
  rw [show 53672 + 40 * a + off + t = 53672 + 40 * a + (off + t) by omega]; exact this

/-- A field of `pull[a]` kept by a run from `SPl`. -/
theorem plU64_keep0 (h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a))
    (hm : Match (envPl m mh) lS m') (hr : lS.regions.length = 2)
    {off : Nat} {v : Word} (hsl : slotR 0 off lS.mem = .keep) (hfs : off + 8 ≤ 40)
    (h : FrameU64 mh (frame cfg m) (53672 + 40 * a + off) v) :
    FrameU64 m' (frame cfg m) (53672 + 40 * a + off) v := by
  intro t ht
  have hb : (envPl m mh).base 0 = frame cfg m + w (53672 + 40 * a) := by
    simp [envPl, entryEnv, Env.base, h12]
  have hb0 : (envPl m mh).byte0 0 (off + t) = (mh.mem (frame cfg m + w (53672 + 40 * a + (off + t)))).getD 0 := by
    simp only [Env.byte0, envPl, entryEnv, List.getD_cons_zero, h12]
    rw [show BitVec.ofNat 64 (off + t) = w (off + t) from rfl, add_w_add]
  have := hm.mem 0 (off + t) (by omega) (by simp [envPl, entryEnv, Env.size]; omega)
  rw [hb, show BitVec.ofNat 64 (off + t) = w (off + t) from rfl, add_w_add,
    slotR_keep hsl ht, hb0] at this
  rw [show 53672 + 40 * a + off + t = 53672 + 40 * a + (off + t) by omega, this,
    show 53672 + 40 * a + (off + t) = 53672 + 40 * a + off + t by omega, h t ht]
  rfl

/-- A `pull[a]` field read by a run from `SPl` (`Sym.init 0 off 8`). -/
theorem pl_init {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (h12 : mh.reg 12 = frame cfg m + w (53672 + 40 * a)) (hm : (53672 + 40 * a + off, v) ∈ L) :
    (Sym.init 0 off 8).eval (envPl m mh) = v := by
  refine init_frame (mh := mh) (f := mh.reg 12) (fun x => ?_) ?_
  · simp [envPl, entryEnv, Env.byte0]
  · intro t ht
    rw [h12, add_w_add, show 53672 + 40 * a + (off + t) = 53672 + 40 * a + off + t by omega]
    exact SlotsAre.get hs hm t ht

/-- A frame slot below `pull` read by a run from `SPl` (`Sym.init 1 off 8`). -/
theorem pl_init1 {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L) {off : Nat} {v : Word}
    (hm : (off, v) ∈ L) : (Sym.init 1 off 8).eval (envPl m mh) = v := by
  refine init_frame (mh := mh) (f := frame cfg m) (fun x => ?_) ?_
  · simp [envPl, entryEnv, Env.byte0]
  · intro t ht; exact SlotsAre.get hs hm t ht

end
end ZesuExec.Fn.SortBlock.C10553
