import ZesuExec.Fn.SortBlock.C9057.QwElem
import ZesuExec.Fn.SortBlock.C10553.PwLeaves4

/-!
# `sort.block.block__anon_9057`: `memcpy` between the items and the cache (programme plan S28)

The 24-byte analogues of `C10553/QwLib.lean`'s `cpy_slices`, `cpyIC`, `cpyCI`, `cpyQ_pre` for this
copy's frame (the cache at `frame + 392`, 512 elements, below the saved registers at `0x32c8`):

* `cpy24_slices`: `memcpy` of `n` elements between two disjoint slices of 24-byte elements;
* `common_cpy9`, `slots_cpy9`: `Common` and the frame slots below the destination kept;
* `cpyIC9` (items into the cache), `cpyCI9` (cache into the items), `cpyQ_pre9` (`memcpy`'s `Pre`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (cpyG cpy_pre)

/-! ## `memcpy` between two slices of 24-byte elements -/

section
variable {mh m'' : Machine}

/-- `memcpy` of `n` elements from slice `(ps, ns)` at `s` into the disjoint slice `(pd, nd)` at
`d`: the destination slice is `cpyG`, the source slice is kept. -/
theorem cpy24_slices (hp : ziskMemcpy mh = some m'')
    {pd ps : Word} {nd ns d s n : Nat} {Gd Gs : Nat → Nat → Byte}
    (hd : SliceIs 24 nd pd mh Gd) (hs : SliceIs 24 ns ps mh Gs)
    (h10 : mh.reg 10 = pd + w (24 * d)) (h11 : mh.reg 11 = ps + w (24 * s))
    (h12 : mh.reg 12 = w (24 * n)) (hdn : d + n ≤ nd) (hsn : s + n ≤ ns)
    (hfd : pd.toNat + 24 * nd < 2 ^ 64) (hfs : ps.toNat + 24 * ns < 2 ^ 64)
    (hdisj : pd.toNat + 24 * nd ≤ ps.toNat ∨ ps.toNat + 24 * ns ≤ pd.toNat)
    (hxd : ∀ x, InRange pd (24 * nd) x → ¬ InRange scratch 8 x)
    (hxs : ∀ x, InRange ps (24 * ns) x → ¬ InRange scratch 8 x) :
    SliceIs 24 nd pd m'' (cpyG Gd Gs d s n) ∧ SliceIs 24 ns ps m'' Gs := by
  have h12' : (mh.reg 12).toNat = 24 * n := by rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hd0 : (mh.reg 10).toNat = pd.toNat + 24 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
  have hs0 : (mh.reg 11).toNat = ps.toNat + 24 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
  have haddr : ∀ {p : Word} {N e o : Nat}, p.toNat + 24 * N < 2 ^ 64 → e < N → o < 24 →
      (p + w (24 * e + o)).toNat = p.toNat + (24 * e + o) := fun {p N e o} hf he ho =>
    toNat_add_ofNat (by have : 24 * (e + 1) ≤ 24 * _ := Nat.mul_le_mul_left 24 he; omega)
  have hinR : ∀ {p : Word} {N e o : Nat}, p.toNat + 24 * N < 2 ^ 64 → e < N → o < 24 →
      InRange p (24 * N) (p + w (24 * e + o)) := fun {p N e o} hf he ho => by
    unfold InRange; rw [haddr hf he ho]
    have : 24 * (e + 1) ≤ 24 * _ := Nat.mul_le_mul_left 24 he; omega
  constructor
  · intro e he o ho
    unfold cpyG
    by_cases hin : d ≤ e ∧ e < d + n
    · rw [if_pos hin]
      have hi : 24 * (e - d) + o < 24 * n := by
        have : 24 * (e - d + 1) ≤ 24 * n := Nat.mul_le_mul_left 24 (by omega)
        omega
      have ha : pd + w (24 * e + o) = mh.reg 10 + w (24 * (e - d) + o) := by
        rw [h10, add_w_add, show 24 * d + (24 * (e - d) + o) = 24 * e + o by
          rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hin.1]]
      have hb : mh.reg 11 + w (24 * (e - d) + o) = ps + w (24 * (s + (e - d)) + o) := by
        rw [h11, add_w_add, Nat.mul_add, Nat.add_assoc]
      have hse : s + (e - d) < ns := by omega
      have hne : mh.reg 10 ≠ mh.reg 11 := fun heq => by
        have := congrArg BitVec.toNat heq
        rw [hd0, hs0] at this
        have : 24 * (d + 1) ≤ 24 * nd := Nat.mul_le_mul_left 24 (by omega)
        have : 24 * (s + 1) ≤ 24 * ns := Nat.mul_le_mul_left 24 (by omega)
        omega
      rw [ha, memcpy_dst hp (by rw [h12']; exact hi) hne
        (by rw [hd0, h12']; have : 24 * (d + n) ≤ 24 * nd := Nat.mul_le_mul_left 24 hdn; omega)
        (by rw [hs0, h12']; have : 24 * (s + n) ≤ 24 * ns := Nat.mul_le_mul_left 24 hsn; omega)
        (by rw [hb]; exact hxs _ (hinR hfs hse ho)), hb]
      exact hs _ hse o ho
    · rw [if_neg hin]
      rw [memcpy_out hp (fun hx => by
          unfold InRange at hx
          rw [h12', hd0, haddr hfd he ho] at hx
          apply hin
          constructor
          · rcases Nat.lt_or_ge e d with h1 | h1
            · have : 24 * (e + 1) ≤ 24 * d := Nat.mul_le_mul_left 24 h1
              omega
            · exact h1
          · rcases Nat.lt_or_ge e (d + n) with h1 | h1
            · exact h1
            · have : 24 * (d + n) ≤ 24 * e := Nat.mul_le_mul_left 24 h1
              omega)
        (hxd _ (hinR hfd he ho))]
      exact hd e he o ho
  · intro e he o ho
    rw [memcpy_out hp (fun hx => by
        unfold InRange at hx
        rw [h12', hd0, haddr hfs he ho] at hx
        have : 24 * (d + n) ≤ 24 * nd := Nat.mul_le_mul_left 24 hdn
        have : 24 * (e + 1) ≤ 24 * ns := Nat.mul_le_mul_left 24 he
        omega)
      (hxs _ (hinR hfs he ho))]
    exact hs e he o ho

end

/-! ## The frame, the cache, `Common` -/

theorem saved_ge9 : ∀ s ∈ cfg.saved, 13000 ≤ s.1 := by decide

section
variable {m mh m'' : Machine}

theorem cbase_toNat9 (h : Pre cfg m) : (cbase m).toNat = (frame cfg m).toNat + 392 := by
  unfold cbase; exact frame_addr h (by decide)

/-- The cache lies in the frame below the saved registers, in the stack and in RAM. -/
theorem cache_fit9 (h : Pre cfg m) :
    (cbase m).toNat + 24 * 512 < 2 ^ 64 ∧ (low cfg m).toNat ≤ (cbase m).toNat ∧
    (cbase m).toNat + 24 * 512 ≤ (low cfg m).toNat + cfg.stack ∧
    Layout.ramLo ≤ (cbase m).toNat ∧ (cbase m).toNat + 24 * 512 ≤ Layout.ramHi := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have := cbase_toNat9 h
  simp only [cfg_fs, cfg_stack] at *; unfold Layout.ramLo Layout.ramHi at *; omega

theorem cache_nscr9 (h : Pre cfg m) : ∀ x, InRange (cbase m) (24 * 512) x → ¬ InRange scratch 8 x :=
  fun x hx => stack_not_scratch h (by
    have := cache_fit9 h; unfold InRange at *; omega)

theorem items_nscr9 (h : Pre cfg m) : ∀ x, InRange (ptr m) (24 * len m) x → ¬ InRange scratch 8 x :=
  fun _ hx => items_not_scratch h hx

theorem ic_disj9 (h : Pre cfg m) :
    (cbase m).toNat + 24 * 512 ≤ (ptr m).toNat ∨ (ptr m).toNat + 24 * len m ≤ (cbase m).toNat := by
  have hd := items_stack h
  have := cache_fit9 h
  simp only [cfgE, cfg_stack] at *; omega

/-- A cache byte as a frame byte below the saved registers. -/
theorem cache_frame9 (h : Pre cfg m) {x : Word} (hx : InRange (cbase m) (24 * 512) x) :
    ∃ j, 392 ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j ∧ j < 12680 := by
  have hc := cbase_toNat9 h
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  refine ⟨x.toNat - (frame cfg m).toNat, ?_, ?_, ?_, ?_⟩
  · unfold InRange at hx; omega
  · unfold InRange at hx; simp only [cfg_fs] at *; omega
  · apply BitVec.eq_of_toNat_eq
    unfold InRange at hx
    rw [frame_addr h (by simp only [cfg_fs] at *; omega)]; omega
  · unfold InRange at hx; omega

theorem cache_frameR9 (h : Pre cfg m) {x : Word} (hx : InRange (cbase m) (24 * 512) x) :
    InRange (frame cfg m) 13000 x := by
  obtain ⟨j, h1, h2, rfl, h3⟩ := cache_frame9 h hx
  unfold InRange; rw [frame_addr h h2]; omega

/-- The frame below the saved registers lies in the stack. -/
theorem frameLo_stack9 (h : Pre cfg m) {x : Word} (hx : InRange (frame cfg m) 13000 x) :
    InRange (low cfg m) cfg.stack x := by
  have := frame_toNat_low h
  unfold InRange at *; simp only [cfg_stack] at *; omega

/-- A `memcpy` into the items or the frame below the saved registers keeps `Common`. -/
theorem common_cpy9 (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      InRange (ptr m) (cfg.E * len m) x ∨ InRange (frame cfg m) 13000 x) : Common cfg m m'' := by
  obtain ⟨hro, h2', h8', hsv, hpres, hout, hsc⟩ := hc
  have hpr := memcpy_preserved hp
  have hW : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → Writes cfg m x := fun x hx =>
    (hd x hx).elim .inl fun hf => .inr (.inl (frameLo_stack9 h hf))
  have keep : ∀ x, ¬ Writes cfg m x → m''.mem x = mh.mem x := fun x hx =>
    memcpy_out hp (fun hx' => hx (hW x hx')) (fun hs => hx (.inr (.inr hs)))
  refine ⟨fun a b hb => ?_, (memcpy_reg hp 2).trans h2', (memcpy_reg hp 8).trans h8',
    fun s hs t ht => ?_, fun j hj => hpr.1 _ (hpres j hj), fun a ha => ?_, fun j hj => hpr.1 _ (hsc j hj)⟩
  · rw [keep _ (rodata_not_writes h hb)]; exact hro a b hb
  · have hle := cfg.saved_le s hs
    have hge := saved_ge9 s hs
    have hst : InRange (low cfg m) cfg.stack (frame cfg m + w (s.1 + t)) := frame_in_stack h (by omega)
    rw [memcpy_out hp (fun hx => by
        rcases hd _ hx with hi | hf
        · exact items_not_stack h hi hst
        · unfold InRange at hf; rw [frame_addr h (by omega)] at hf; omega)
      (stack_not_scratch h hst)]
    exact hsv s hs t ht
  · rw [keep _ ha]; exact hout a ha

/-- Frame bytes below `lo`, with the `memcpy` destination in the items or from `frame + lo` on,
are kept. -/
theorem frame_cpy9 {lo : Nat} (h : Pre cfg m) (hp : ziskMemcpy mh = some m'')
    (hd : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x →
      InRange (ptr m) (cfg.E * len m) x ∨ ∃ j, lo ≤ j ∧ j < cfg.fs ∧ x = frame cfg m + w j)
    (hlo : lo ≤ cfg.fs) : ∀ j < lo, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj
  have hst := frame_in_stack h (show j < cfg.fs by omega)
  refine memcpy_out hp (fun hx => ?_) (stack_not_scratch h hst)
  rcases hd _ hx with hi | ⟨j', hj', hj'', he⟩
  · exact items_not_stack h hi hst
  · have := congrArg BitVec.toNat he
    rw [frame_addr h (by omega), frame_addr h hj''] at this; omega

/-- `memcpy`'s destination lies in the slice. -/
theorem dst_in9 {p : Word} {N d n : Nat} (hf : p.toNat + 24 * N < 2 ^ 64) (hdn : d + n ≤ N)
    {x : Word} (h10 : mh.reg 10 = p + w (24 * d)) (h12 : mh.reg 12 = w (24 * n))
    (hx : InRange (mh.reg 10) (mh.reg 12).toNat x) : InRange p (24 * N) x := by
  have : 24 * (d + n) ≤ 24 * N := Nat.mul_le_mul_left 24 hdn
  have h12' : (mh.reg 12).toNat = 24 * n := by rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  have hd0 : (mh.reg 10).toNat = p.toNat + 24 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
  unfold InRange at *; rw [h12', hd0] at hx; omega

/-! ## Items ↔ cache -/

/-- `memcpy` of `n` items from `s` into the cache at `d`: `Common`, the items kept, the cache
`cpyG`, the frame below the cache (392 bytes) and every register kept. -/
theorem cpyIC9 (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    {Gc Ch : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh Gc)
    (hC : CacheIs m mh Ch) {d s n : Nat}
    (h10 : mh.reg 10 = cpk m d) (h11 : mh.reg 11 = ip m s) (h12 : mh.reg 12 = w (24 * n))
    (hdn : d + n ≤ 512) (hsn : s + n ≤ len m) :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' Gc ∧ CacheIs m m'' (cpyG Ch Gc d s n) ∧
      (∀ j < 392, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hcf := cache_fit9 h
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (cbase m) (24 * 512) x :=
    fun x hx => dst_in9 hcf.1 hdn h10 h12 hx
  obtain ⟨hC', hI'⟩ := cpy24_slices hp hC hI h10 h11 h12 hdn hsn hcf.1 (by simpa [cfgE] using hfit)
    (by have := ic_disj9 h; omega) (cache_nscr9 h) (items_nscr9 h)
  refine ⟨common_cpy9 h hc hp fun x hx => .inr (cache_frameR9 h (hdst x hx)), hI', hC',
    frame_cpy9 h hp (fun x hx => .inr (by
      obtain ⟨j, h1, h2, h3, -⟩ := cache_frame9 h (hdst x hx); exact ⟨j, h1, h2, h3⟩)) (by decide),
    memcpy_reg hp⟩

/-- `memcpy` of `n` cache elements from `s` into the items at `d`. -/
theorem cpyCI9 (h : Pre cfg m) (hc : Common cfg m mh) (hp : ziskMemcpy mh = some m'')
    {Gm Ch : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh Gm)
    (hC : CacheIs m mh Ch) {d s n : Nat}
    (h10 : mh.reg 10 = ip m d) (h11 : mh.reg 11 = cpk m s) (h12 : mh.reg 12 = w (24 * n))
    (hdn : d + n ≤ len m) (hsn : s + n ≤ 512) :
    Common cfg m m'' ∧ SliceIs cfg.E (len m) (ptr m) m'' (cpyG Gm Ch d s n) ∧ CacheIs m m'' Ch ∧
      (∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      (∀ r, m''.reg r = mh.reg r) := by
  have hfit := pre_hfit h
  have hcf := cache_fit9 h
  have hfit' : (ptr m).toNat + 24 * len m < 2 ^ 64 := by simpa [cfgE] using hfit
  have hdst : ∀ x, InRange (mh.reg 10) (mh.reg 12).toNat x → InRange (ptr m) (cfg.E * len m) x :=
    fun x hx => dst_in9 hfit' hdn h10 h12 hx
  obtain ⟨hI', hC'⟩ := cpy24_slices hp hI hC h10 h11 h12 hdn hsn hfit' hcf.1
    (by have := ic_disj9 h; omega) (items_nscr9 h) (cache_nscr9 h)
  exact ⟨common_cpy9 h hc hp fun x hx => .inl (hdst x hx), hI', hC',
    frame_cpy9 h hp (fun x hx => .inl (hdst x hx)) (Nat.le_refl _), memcpy_reg hp⟩

/-- `memcpy`'s `Pre` for a copy between the items and the cache (`dir`: into the cache). -/
theorem cpyQ_pre9 (h : Pre cfg m) (hc : Common cfg m mh) {Gm Ch : Nat → Nat → Byte}
    (hI : SliceIs cfg.E (len m) (ptr m) mh Gm) (hC : CacheIs m mh Ch)
    {d s n : Nat} (dir : Bool)
    (h10 : mh.reg 10 = if dir then cpk m d else ip m d) (h11 : mh.reg 11 = if dir then ip m s else cpk m s)
    (h12 : mh.reg 12 = w (24 * n))
    (hdn : d + n ≤ if dir then 512 else len m) (hsn : s + n ≤ if dir then len m else 512)
    (hra : RetAligned mh) : MemcpyPre mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hcf := cache_fit9 h
  have hl28 := lvLen h
  simp only [cfgE] at hfit hram
  have hn : n ≤ 2 ^ 28 := by cases dir <;> simp only [Bool.false_eq_true, if_false, if_true] at hdn <;> omega
  have h12' : (mh.reg 12).toNat = 24 * n := by
    rw [h12]; simp only [w, BitVec.toNat_ofNat]; omega
  refine cpy_pre hra hc.2.2.2.2.2.2 fun h0 => ?_
  rw [h12']
  cases dir <;> simp only [Bool.false_eq_true, if_false, if_true] at h10 h11 hdn hsn
  · have hs := Nat.mul_le_mul_left 24 hsn
    have hd := Nat.mul_le_mul_left 24 hdn
    have t10 : (mh.reg 10).toNat = (ptr m).toNat + 24 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
    have t11 : (mh.reg 11).toNat = (cbase m).toNat + 24 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by omega, by omega⟩, fun i hi => ?_⟩
    · rw [h11, cpk, add_w_add]; exact slice_some hC (by rw [cfgE]; omega)
    · rw [h10, ip, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
  · have hs := Nat.mul_le_mul_left 24 hsn
    have hd := Nat.mul_le_mul_left 24 hdn
    have t10 : (mh.reg 10).toNat = (cbase m).toNat + 24 * d := by rw [h10]; exact toNat_add_ofNat (by omega)
    have t11 : (mh.reg 11).toNat = (ptr m).toNat + 24 * s := by rw [h11]; exact toNat_add_ofNat (by omega)
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_, ⟨by omega, by omega⟩, fun i hi => ?_⟩
    · rw [h11, ip, add_w_add]; exact slice_some hI (by rw [cfgE]; omega)
    · rw [h10, cpk, add_w_add]; exact slice_some hC (by rw [cfgE]; omega)

/-! ## The inlined element copy into the items -/

/-- An element copy (run from `SEl`) into `items[k]`: `Common`, the items `cpyG` of one element,
the cache and the frame kept. -/
theorem elToItems {m' : Machine} {r0 r1 rd s rs : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envEl r0 r1 rd m mh) lS m')
    (hso : SameOutside (InWritable (envEl r0 r1 rd m mh) (SEl r0 r1 rd)) mh m')
    (hreg : lS.regions.length = 4) (hw : lS.mem = cp3 s) (hs : s = 0 ∧ rs = r0 ∨ s = 1 ∧ rs = r1)
    (h2 : lS.reg 2 = .ptr 3 0) (h8 : lS.reg 8 = .ptr 3 cfg.fs)
    {k e : Nat} (hk : k < len m) (hdst : mh.reg (Fin.ofNat 32 rd) = ip m k)
    {Gs Ch Gi : Nat → Nat → Byte} (hsrc : ∀ o < 24, mh.mem (mh.reg (Fin.ofNat 32 rs) + w o) = some (Gs e o))
    (hC : CacheIs m mh Ch) (hI : SliceIs cfg.E (len m) (ptr m) mh Gi) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (cpyG Gi Gs k e 1) ∧ CacheIs m m' Ch ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hfit : (ptr m).toNat + 24 * len m < 2 ^ 64 := by simpa [cfgE] using pre_hfit h
  have hk0 := itemN0 h hk
  simp only [cfgE] at hk0
  have hst : ∀ x, InRange (low cfg m) cfg.stack x → ¬ InRange (ip m k) 24 x := fun x hx hx' =>
    items_not_stack h (elem_in h hk hx') hx
  obtain ⟨hd, hout⟩ := elStep h hc hm hso hreg hw hs (by rw [hdst]; simp only [ip]; omega)
  rw [hdst] at hd hout
  have hsp := el_sp hc hm h2 h8
  refine ⟨elCommon h hc (.inr ⟨k, hk, rfl⟩) (fun j hj => by rw [hd j hj]; rfl) hout hsp.1 hsp.2,
    slice_el hk hfit hI hsrc (fun j hj => by rw [hd j hj]) hout,
    hC.keep fun e' he' o ho => hout _ (hst _ ?_), fun j hj => hout _ (hst _ (frame_in_stack h hj))⟩
  have := cache_fit9 h
  have ha : (cbase m + w (cfg.E * e' + o)).toNat = (cbase m).toNat + (24 * e' + o) := by
    simp only [cfgE] at ho ⊢; exact toNat_add_ofNat (by omega)
  unfold InRange; rw [ha]; simp only [cfgE] at ho; omega

/-! ## The inlined swap of two items (`SSw`, the 2-way rotation's `mem.reverse` loops) -/

/-- `G` with items `x` and `y` exchanged. -/
def swG (G : Nat → Nat → Byte) (x y : Nat) (e o : Nat) : Byte :=
  if e = x then G y o else if e = y then G x o else G e o

/-- The write list exchanges regions 0 and 1 (24 bytes each), read with `memSrc` (`decide`). -/
def swB (ws : List Write) : Bool :=
  (List.range 24).all fun j => MergeInPlace.memSrc ws 0 j == some (1, j) && MergeInPlace.memSrc ws 1 j == some (0, j)

/-- An address in element `x` lies in element `e`'s range only for `e = x`. -/
theorem ip_range (h : Pre cfg m) {x e o : Nat} (hx : x < len m) (he : e < len m) (ho : o < 24)
    (hr : InRange (ip m x) 24 (ptr m + w (cfg.E * e + o))) : e = x := by
  have a := itemN h he (j := o) (by simp only [cfgE]; omega)
  have b := itemN0 h hx
  simp only [ip, cfgE] at a b hr ⊢
  unfold InRange at hr; rw [a, b] at hr; omega

/-- A run from `SSw rX oX rY oY` that exchanges its two elements (`swapB`, checked on the write
list) and writes nothing of the frame, the two elements items `x ≠ y`: `Common`, the items
exchanged (`swG`), every frame byte kept. -/
theorem swStep {m' : Machine} {rX oX rY oY : Nat} {lS : SState} (h : Pre cfg m) (hc : Common cfg m mh)
    (hm : Match (envSw rX oX rY oY m mh) lS m')
    (hso : SameOutside (InWritable (envSw rX oX rY oY m mh) (SSw rX oX rY oY)) mh m')
    (hlen : lS.regions.length = 3) (hsw : swB lS.mem = true)
    (hnf : (lS.mem.all fun x => x.r != 2) = true)
    (h2 : lS.reg 2 = .ptr 2 0) (h8 : lS.reg 8 = .ptr 2 cfg.fs)
    {x y : Nat} (hx : mh.reg (Fin.ofNat 32 rX) - w oX = ip m x) (hy : mh.reg (Fin.ofNat 32 rY) - w oY = ip m y)
    (hxl : x < len m) (hyl : y < len m) (hxy : x ≠ y)
    {G : Nat → Nat → Byte} (hI : SliceIs cfg.E (len m) (ptr m) mh G) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (swG G x y) ∧
      (∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) := by
  have hb0 : (envSw rX oX rY oY m mh).base 0 = ip m x := by simp [envSw, entryEnv, Env.base, hx]
  have hb1 : (envSw rX oX rY oY m mh).base 1 = ip m y := by simp [envSw, entryEnv, Env.base, hy]
  have hb2 : (envSw rX oX rY oY m mh).base 2 = frame cfg m := by simp [envSw, entryEnv, Env.base]
  have hm0 : ∀ r j, (envSw rX oX rY oY m mh).byte0 r j =
      (mh.mem ((envSw rX oX rY oY m mh).base r + w j)).getD 0 := fun _ _ => rfl
  simp only [swB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hsw
  have hnf' : ∀ x ∈ lS.mem, x.r ≠ 2 := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hnf; exact hnf
  have hw0 : ∀ j < 24, m'.mem (ip m x + w j) = some ((mh.mem (ip m y + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envSw, entryEnv, Env.size]; omega) (hsw j hj).1
    rw [hb0, hm0, hb1] at this; exact this
  have hw1 : ∀ j < 24, m'.mem (ip m y + w j) = some ((mh.mem (ip m x + w j)).getD 0) := by
    intro j hj
    have := MergeInPlace.mem_of_src hm (by omega) (by simp [envSw, entryEnv, Env.size]; omega) (hsw j hj).2
    rw [hb1, hm0, hb0] at this; exact this
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
    intro j hj
    have := hm.mem 2 j (by omega) (by simp [envSw, entryEnv, Env.size]; omega)
    rw [hb2, memByte_none hnf', hm0, hb2] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (el_frame h hc hj)
    rw [this, hb]; rfl
  have hxN := itemN0 h hxl
  have hyN := itemN0 h hyl
  have hfit := pre_hfit h
  simp only [cfgE] at hxN hyN hfit
  have hch : ∀ a, m'.mem a ≠ mh.mem a → InRange (ip m x) 24 a ∨ InRange (ip m y) 24 a := by
    intro a ha
    by_cases hW : InWritable (envSw rX oX rY oY m mh) (SSw rX oX rY oY) a
    · obtain ⟨k, R, j, hR, -, hj, rfl⟩ := MergeInPlace.inW_entry hW
      rcases k with _ | _ | _ | k
      · have hj' : j < 24 := by simpa using hj
        refine .inl ?_
        show InRange _ 24 ((mh.reg (Fin.ofNat 32 rX) - w oX) + w j); rw [hx]
        have := toNat_add_ofNat (b := ip m x) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · have hj' : j < 24 := by simpa using hj
        refine .inr ?_
        show InRange _ 24 ((mh.reg (Fin.ofNat 32 rY) - w oY) + w j); rw [hy]
        have := toNat_add_ofNat (b := ip m y) (j := j) (by simp only [ip]; omega)
        unfold InRange; rw [this]; omega
      · exact absurd (hfk j (by simpa using hj)) (by simpa using ha)
      · simp at hR
    · exact absurd (hso a hW) ha
  have hsp : m'.reg 2 = mh.reg 2 ∧ m'.reg 8 = mh.reg 8 := by
    obtain ⟨-, hs2, hs8, -⟩ := hc
    constructor
    · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _; rw [h2]; simp [Sym.eval, hb2, hs2]
    · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
      rw [h8, hs8]; simp only [Sym.eval, hb2]; unfold frame; exact ofInt_cancel _ _
  refine ⟨common_frame h hc (fun a ha => .inr ?_) (fun j hj => by rw [hfk j hj]; exact el_frame h hc hj)
    hsp.1 hsp.2, fun e he o ho => ?_, hfk⟩
  · rcases hch a ha with hr | hr
    · exact elem_in h hxl hr
    · exact elem_in h hyl hr
  · simp only [cfgE] at ho
    unfold swG
    by_cases ex : e = x
    · subst ex
      have hv := hI y hyl o (by simp only [cfgE]; omega)
      rw [if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl, hw0 o ho,
        ip, add_w_add, show ptr m + w (24 * y + o) = ptr m + BitVec.ofNat 64 (cfg.E * y + o) from rfl, hv]; rfl
    by_cases ey : e = y
    · subst ey
      have hv := hI x hxl o (by simp only [cfgE]; omega)
      rw [if_neg ex, if_pos rfl, show ptr m + w (cfg.E * e + o) = ip m e + w o by rw [ip, add_w_add]; rfl,
        hw1 o ho, ip, add_w_add, show ptr m + w (24 * x + o) = ptr m + BitVec.ofNat 64 (cfg.E * x + o) from rfl, hv]; rfl
    rw [if_neg ex, if_neg ey]
    refine (Classical.byContradiction fun hne => ?_ : m'.mem _ = mh.mem _).trans (hI e he o (by simp only [cfgE]; omega))
    rcases hch _ hne with hr | hr
    · exact ex (ip_range h hxl he ho hr)
    · exact ey (ip_range h hyl he ho hr)

/-- Swap `i` of a reversal of `[lo, lo+L)` as an exchange of its two items. -/
theorem swG_revAt {lo L i x y : Nat} (F : Nat → Nat → Byte) (hi : 2 * i + 2 ≤ L)
    (hxy : x = lo + i ∧ y = lo + (L - 1 - i) ∨ x = lo + (L - 1 - i) ∧ y = lo + i) :
    swG (Rotate.revAt lo L i 0 F) x y = Rotate.revAt lo L (i + 1) 0 F := by
  funext e o
  simp only [swG, Rotate.revAt]
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases e1 : e = lo + i
    · subst e1; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    by_cases e2 : e = lo + (L - 1 - i)
    · subst e2; rw [if_neg e1, if_pos rfl, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    rw [if_neg e1, if_neg e2]
    by_cases hc : lo ≤ e ∧ e < lo + L ∧ (e - lo < i ∨ L - 1 - (e - lo) < i)
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · by_cases e1 : e = lo + (L - 1 - i)
    · subst e1; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    by_cases e2 : e = lo + i
    · subst e2; rw [if_neg e1, if_pos rfl, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    rw [if_neg e1, if_neg e2]
    by_cases hc : lo ≤ e ∧ e < lo + L ∧ (e - lo < i ∨ L - 1 - (e - lo) < i)
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]

end

end ZesuExec.Fn.SortBlock.C9057
