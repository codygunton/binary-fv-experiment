import ZesuExec.Fn.SortBlock.C9057.IpW6Leaves1

/-!
# `sort.block.block__anon_9057`: a run that permutes whole items (S33 wave 2, W6)

For the start states of `B9057+0x578c` (`S2.SD0`–`SD3`: region 0 the frame, regions `1 … n` items
`els`, 24 bytes each): `pstep`, a run whose item regions take their bytes from item regions `σ k`
(`permB`, checked on the write list) and whose frame writes stay below `lo` (`lowB`): `Common`, the
items' new bytes, what changed, the frame from `lo` kept; `slice_of` turns that into `SliceIs` of a
given item function. Frame slots, frame words (`sN2`, `slS`) and the cache across a step that keeps
the frame.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

set_option maxRecDepth 8000

namespace W6

theorem not_saved {j : Nat} (hj : j < 12784) : j ∉ savedOffs cfg := by
  simp only [savedOffs, cfg, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, not_exists, not_and]
  intro s hs t ht
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Regions `1 … n` (items) take their bytes from regions `σ k` (one of `1 … n`). -/
def permB (ws : List Write) (n : Nat) (σ : Nat → Nat) : Bool :=
  (List.range n).all fun k => decide (1 ≤ σ (k + 1) ∧ σ (k + 1) ≤ n) &&
    (List.range 24).all fun j => MergeInPlace.memSrc ws (k + 1) j == some (σ (k + 1), j)

/-- The frame's writes stay below `lo`. -/
def lowB (ws : List Write) (lo : Nat) : Bool := ws.all fun x => x.r != 0 || decide (x.off + x.n ≤ lo)

/-- The frame and the items `els`. -/
abbrev envE (m mh : Machine) (els : List Nat) : Env :=
  entryEnv mh ((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24)))

theorem envE_base0 (m mh : Machine) (els : List Nat) : (envE m mh els).base 0 = frame cfg m := by
  simp [envE, entryEnv, Env.base]

theorem envE_base {m mh : Machine} {els : List Nat} {k : Nat} (hk : k < els.length) :
    (envE m mh els).base (k + 1) = ip m els[k] := by
  simp [envE, entryEnv, Env.base, List.getD_eq_getElem?_getD, hk]

theorem envE_size {m mh : Machine} {els : List Nat} {k : Nat} (hk : k < els.length) :
    (envE m mh els).size (k + 1) = 24 := by
  simp [envE, entryEnv, Env.size, List.getD_eq_getElem?_getD, hk]

theorem envE_size0 (m mh : Machine) (els : List Nat) : (envE m mh els).size 0 = cfg.fs := by
  simp [envE, entryEnv, Env.size]

theorem getD_lt {l : List Nat} {k : Nat} (hk : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- A run from the frame and items `els` that permutes the items (`permB`) and writes the frame
only below `lo`. -/
theorem pstep {els : List Nat} {σ : Nat → Nat} {S0 lS : SState}
    {m mh m' : Machine} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envE m mh els) lS m') (hR0 : S0.regions = frameR cfg :: els.map (fun _ => elemW))
    (hso0 : SameOutside (InWritable (envE m mh els) S0) mh m')
    (hlen : els.length + 1 ≤ lS.regions.length)
    (hp : permB lS.mem els.length σ = true) {lo : Nat} (hlo : lo ≤ 392) (hfw : lowB lS.mem lo = true)
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs)
    (hlt : ∀ e ∈ els, e < len m) {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧
      (∀ k (hk : k < els.length), ∀ o < 24, m'.mem (ip m els[k] + w o) = some (G (els.getD (σ (k + 1) - 1) 0) o)) ∧
      (∀ a, m'.mem a ≠ mh.mem a → (∃ k < els.length, InRange (ip m (els.getD k 0)) 24 a) ∨
        ∃ j < lo, a = frame cfg m + w j) ∧
      (∀ j, lo ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hfs : cfg.fs = 13104 := cfg_fs
  have hso : SameOutside (InWritable (envE m mh els)
      (entryState (fun _ => none) (frameR cfg :: els.map (fun _ => elemW)) [])) mh m' := by
    intro a ha; apply hso0 a; intro ⟨r, R, j, h1, h2, h3, h4⟩; apply ha
    exact ⟨r, R, j, by rw [hR0] at h1; simpa [entryState] using h1, h2, h3, h4⟩
  have hfit := pre_hfit h
  simp only [cfgE] at hfit
  have hm0 : ∀ r j, (envE m mh els).byte0 r j = (mh.mem ((envE m mh els).base r + w j)).getD 0 :=
    fun _ _ => rfl
  simp only [permB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  -- the items
  have hw : ∀ k (hk : k < els.length), ∀ o < 24,
      m'.mem (ip m els[k] + w o) = some (G (els.getD (σ (k + 1) - 1) 0) o) := by
    intro k hk o ho
    obtain ⟨⟨s1, s2⟩, hs⟩ := hp k hk
    have := MergeInPlace.mem_of_src hm (by omega) (by rw [envE_size hk]; exact ho) (hs o ho)
    have hk' : σ (k + 1) - 1 < els.length := by omega
    rw [envE_base hk, hm0, show σ (k + 1) = (σ (k + 1) - 1) + 1 by omega, envE_base hk'] at this
    rw [this, getD_lt hk']
    have hel := hlt _ (List.getElem_mem hk')
    have hv := hI _ hel o (by simp only [cfgE]; omega)
    rw [show ptr m + w (cfg.E * els[σ (k + 1) - 1] + o) = ip m els[σ (k + 1) - 1] + w o by
      rw [ip, add_w_add]; rfl] at hv
    rw [hv]; rfl
  -- the frame from lo
  have hhi : ∀ j, lo ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj1 hj2
    have := hm.mem 0 j (by omega) (by rw [envE_size0]; exact hj2)
    have hn : memByte (envE m mh els) lS.mem 0 j = (envE m mh els).byte0 0 j := by
      unfold memByte
      rw [List.find?_eq_none.mpr fun x hx => ?_]
      simp only [lowB, List.all_eq_true] at hfw
      have := hfw x hx
      simp only [Write.covers, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true,
        beq_iff_eq] at this ⊢
      omega
    rw [envE_base0] at this
    rw [hn, hm0, envE_base0] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj2)
    have e : w j = BitVec.ofNat 64 j := rfl
    rw [e] at hb ⊢
    rw [this, hb]; rfl
  -- what changed
  have hch : ∀ a, m'.mem a ≠ mh.mem a → (∃ k < els.length, InRange (ip m (els.getD k 0)) 24 a) ∨
      ∃ j < lo, a = frame cfg m + w j := by
    intro a ha
    by_cases hW : InWritable (envE m mh els) (entryState (fun _ => none) (frameR cfg :: els.map (fun _ => elemW)) []) a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | k
      · have hj' : j < cfg.fs := by simpa using hj
        refine .inr ⟨j, ?_, by simp⟩
        rcases Nat.lt_or_ge j lo with h' | h'
        · exact h'
        · exact absurd (hhi j h' hj') (by simpa using ha)
      · have hk : k < els.length := by
          rcases Nat.lt_or_ge k els.length with hk | hk
          · exact hk
          · simp [List.getD_eq_getElem?_getD, hk] at hj
        have hj' : j < 24 := by simpa [List.getD_eq_getElem?_getD, hk] using hj
        refine .inl ⟨k, hk, ?_⟩
        have hel := hlt _ (List.getElem_mem hk)
        have hN := itemN0 h hel
        simp only [cfgE] at hN
        have eb : ((((frame cfg m, cfg.fs) :: els.map (fun e => (ip m e, 24))).getD (k + 1) (0, 0)).1) =
            ip m els[k] := by simp [List.getD_eq_getElem?_getD, hk]
        rw [eb, getD_lt hk]
        have := toNat_add_ofNat (b := ip m els[k]) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; simp only [ip]; omega
    · exact absurd (hso a hW) ha
  have hb0 := envE_base0 m mh els
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb0, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb0]; unfold frame; exact ofInt_cancel _ _
  refine ⟨common_frame h hc (fun a ha => ?_) (fun j hj => ?_) hsp.1 hsp.2, hw, hch, hhi⟩
  · rcases hch a ha with ⟨k, hk, hr⟩ | ⟨j, hj, rfl⟩
    · rw [getD_lt hk] at hr
      exact .inr (elem_in h (hlt _ (List.getElem_mem hk)) (by simpa [ip] using hr))
    · exact .inl ⟨j, by omega, rfl, not_saved (by omega)⟩
  · have := hm.mem 0 j (by omega) (by rw [envE_size0]; exact hj)
    rw [envE_base0] at this; rw [this]; rfl

/-- The items after a `pstep`: `G'` agrees with the moved rows on the regions' items and with `G`
elsewhere. -/
theorem slice_of {els : List Nat} {σ : Nat → Nat} {lo : Nat} {m mh m' : Machine} (h : Pre cfg m)
    (hlt : ∀ e ∈ els, e < len m) {G G' : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G)
    (hw : ∀ k (hk : k < els.length), ∀ o < 24, m'.mem (ip m els[k] + w o) = some (G (els.getD (σ (k + 1) - 1) 0) o))
    (hch : ∀ a, m'.mem a ≠ mh.mem a → (∃ k < els.length, InRange (ip m (els.getD k 0)) 24 a) ∨
        ∃ j < lo, a = frame cfg m + w j) (hlo : lo ≤ cfg.fs)
    (hin : ∀ k (hk : k < els.length), ∀ o < 24, G' els[k] o = G (els.getD (σ (k + 1) - 1) 0) o)
    (hout : ∀ e, (∀ k < els.length, els.getD k 0 ≠ e) → ∀ o < 24, G' e o = G e o) :
    SliceIs cfg.E (len m) (ptr m) m' G' := by
  intro e he o ho
  simp only [cfgE] at ho
  have ea : ptr m + w (cfg.E * e + o) = ip m e + w o := by rw [ip, add_w_add]; rfl
  by_cases hk : ∃ k < els.length, els.getD k 0 = e
  · obtain ⟨k, hk, rfl⟩ := hk
    rw [ea, getD_lt hk, hw k hk o ho, hin k hk o ho]
  · have hne : ∀ k < els.length, els.getD k 0 ≠ e := fun k hk' he' => hk ⟨k, hk', he'⟩
    rw [hout e hne o ho]
    refine (Classical.byContradiction fun hc => ?_ : m'.mem _ = mh.mem _).trans (hI e he o (by simp only [cfgE]; omega))
    rcases hch _ hc with ⟨k, hk', hr⟩ | ⟨j, hj, hj'⟩
    · have hel : els.getD k 0 < len m := by rw [getD_lt hk']; exact hlt _ (List.getElem_mem hk')
      exact hne k hk' (ip_range h hel he ho hr).symm
    · have h1 := items_not_stack h (elem_in h he (a := ptr m + w (cfg.E * e + o)) (by
        have := itemN h he (j := o) (by simp only [cfgE]; omega)
        have := itemN0 h he
        unfold InRange; omega))
      exact h1 (hj' ▸ frame_in_stack h (by omega))

/-- Frame slots across a step that keeps the frame bytes. -/
theorem slots_keepF {m mh m' : Machine}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hL, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    refine ⟨h1.keep fun t ht => ?_, slots_keepF hk hL.2 h2⟩
    exact hk (o + t) (by rw [cfg_fs]; omega)

/-- The cache across a step that keeps the frame from byte 392. -/
theorem cache_keepF {m mh m' : Machine} (h : Pre cfg m) {Ch : Nat → Nat → Byte}
    (hk : ∀ j, 392 ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hC : CacheIs m mh Ch) : CacheIs m m' Ch := by
  refine hC.keep fun e he o ho => ?_
  have hf := cache_fit9 h
  simp only [cfgE] at ho
  obtain ⟨j, h1, h2, hx, -⟩ := cache_frame9 h (x := cbase m + w (cfg.E * e + o)) (by
    have := toNat_add_ofNat (b := cbase m) (j := cfg.E * e + o) (by simp only [cfgE]; omega)
    unfold InRange; rw [this]; simp only [cfgE]; omega)
  rw [hx]; exact hk j h1 h2

theorem byteList_congr {f g : Nat → Byte} : ∀ {k n : Nat}, (∀ j, k ≤ j → j < k + n → f j = g j) →
    byteList f k n = byteList g k n
  | _, 0, _ => rfl
  | k, n + 1, h => by
    simp only [byteList]
    rw [h k (Nat.le_refl _) (by omega), byteList_congr fun j h1 h2 => h j (by omega) (by omega)]

/-- A frame word across a step that keeps the frame. -/
theorem sN2_keepF {m mh m' : Machine}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) {o : Nat}
    (ho : o + 8 ≤ 13104 := by decide) : S2.sN2 o m m' = S2.sN2 o m mh := by
  unfold S2.sN2 MergeInPlace.u64
  rw [byteList_congr fun j h1 h2 => by rw [hk j (by rw [cfg_fs]; omega)]]

theorem slS_keepF {m mh m' : Machine}
    (hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) : slS m m' = slS m mh := by
  unfold slS MergeInPlace.u64
  rw [byteList_congr fun j h1 h2 => by rw [hk j (by rw [cfg_fs]; omega)]]

theorem wdec {k : Nat} (h1 : 1 ≤ k) (hl : k < 2 ^ 64) :
    w k + BitVec.ofNat 64 18446744073709551615 = w (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [w, BitVec.toNat_ofNat]
  omega

/-- Regions 1 and 2 exchanged. -/
def sw12 (r : Nat) : Nat := if r = 1 then 2 else if r = 2 then 1 else r

/-- `x` with `x 12` set. -/
def set12 (x : Vars) (k : Nat) : Vars := fun j => if j = 12 then k else x j

end W6

end ZesuExec.Fn.SortBlock.C9057
