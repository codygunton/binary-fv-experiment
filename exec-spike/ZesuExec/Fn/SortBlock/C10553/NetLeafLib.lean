import ZesuExec.Fn.SortBlock.C10553.NetLemmas

/-!
# `sort.block.block__anon_10553`: glue for the generated network leaves (programme plan S28)

The leaves of the network cuts (`C10553/NetLeaves*.lean`) are generated per kind
(`tools/sortnet/leaves.py`). This file holds what they share beyond `C10553/NetLemmas.lean`:

* budgets read off the form (`bN_dc`, `bS_dc`, `bNs_dc`, `bSs_dc`): `netB len (dec …) + L`;
* a run from a swap loop (`stepWd_net`): `Common`, the exchange one byte further;
* the swap loop's register at byte `kb` (`swp_base`) and its end test (`swp_next`, `swp_last`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy lexLt)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

section
variable {m mh m' : Machine} {k D n j : Nat}

/-! ## Budgets -/

theorem dec_le_len' (hlo : LoopOk m k D) : dec m D k ≤ len m := by
  have h := decAt_mono (S := sS m D) (sR_lt hlo) (show k ≤ D from Nat.le_of_lt hlo.2.2.2.1)
  rw [decAt_D (sR_lt hlo)] at h
  rw [len_eq hlo]; exact h

theorem dc_toNat (h : Pre cfg m) (hlo : LoopOk m k D) : (w (dec m D k)).toNat = dec m D k := by
  have := dec_le_len' hlo; have := len_lt h
  simp only [w, BitVec.toNat_ofNat]; omega

theorem bN_dc {rd L : Nat} {rs : List (Nat × NT)}
    (hr : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n j))) (hm : (rd, NT.dc) ∈ rs)
    (h : Pre cfg m) (hlo : LoopOk m k D) : bN rd L m mh = netB (len m) (dec m D k) + L := by
  have e : mh.reg (Fin.ofNat 32 rd) = w (dec m D k) := regsAre_get hr (List.mem_map.mpr ⟨_, hm, rfl⟩)
  unfold bN; rw [e, dc_toNat h hlo]

theorem bS_dc {rd lo hi L : Nat} {rs : List (Nat × NT)}
    (hr : RegsAre mh (rs.map fun p => (p.1, p.2.eval m k D n j))) (hm : (rd, NT.dc) ∈ rs)
    (h : Pre cfg m) (hlo : LoopOk m k D) : bS rd lo hi L m mh = netB (len m) (dec m D k) + L +
      6 * (mh.reg (Fin.ofNat 32 hi) - mh.reg (Fin.ofNat 32 lo)).toNat := by
  have e : mh.reg (Fin.ofNat 32 rd) = w (dec m D k) := regsAre_get hr (List.mem_map.mpr ⟨_, hm, rfl⟩)
  unfold bS; rw [e, dc_toNat h hlo]

theorem u64_dc {sl : Nat} {ss : List (Nat × NT)} (hs : SlotsOk m mh k D n j ss) (hm : (sl, NT.dc) ∈ ss)
    (h : Pre cfg m) (hlo : LoopOk m k D) : MergeInPlace.u64 mh (frame cfg m) sl = dec m D k := by
  have e := MergeInPlace.SlotsAre.get hs (List.mem_map.mpr ⟨_, hm, rfl⟩)
  rw [MergeInPlace.u64_frame e]; exact dc_toNat h hlo

theorem bNs_dc {sl L : Nat} {ss : List (Nat × NT)} (hs : SlotsOk m mh k D n j ss)
    (hm : (sl, NT.dc) ∈ ss) (h : Pre cfg m) (hlo : LoopOk m k D) :
    bNs sl L m mh = netB (len m) (dec m D k) + L := by
  unfold bNs; rw [u64_dc hs hm h hlo]

theorem bSs_dc {sl lo hi L : Nat} {ss : List (Nat × NT)} (hs : SlotsOk m mh k D n j ss)
    (hm : (sl, NT.dc) ∈ ss) (h : Pre cfg m) (hlo : LoopOk m k D) :
    bSs sl lo hi L m mh = netB (len m) (dec m D k) + L +
      6 * (mh.reg (Fin.ofNat 32 hi) - mh.reg (Fin.ofNat 32 lo)).toNat := by
  unfold bSs; rw [u64_dc hs hm h hlo]

/-! ## The swap loop -/

/-- The swap loop's register minus its offset is byte `kb` of the first element. -/
theorem swp_base {lo off x kb : Nat}
    (hr : mh.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * (dec m D k + x) + off + kb)) :
    mh.reg (Fin.ofNat 32 lo) - w off = ptr m + w (cfg.E * (dec m D k + x) + kb) := by
  rw [hr]; exact sub_off _ _ _ _

/-- A run from the swap loop of positions `x < y` at byte `kb`: `Common`, byte `kb` exchanged. -/
theorem stepWd_net {lS : SState} {lo off x y kb : Nat} (h : Pre cfg m) (hc : Common cfg m mh)
    (hlo : LoopOk m k D) (hn : RangeN m k D n) (hxy : x < y) (hy : y < n) (hkb : kb < cfg.E)
    (hi : NetItems m mh k D n j (dec m D k + x) (dec m D k + y) kb)
    (hbase : mh.reg (Fin.ofNat 32 lo) - w off = ptr m + w (cfg.E * (dec m D k + x) + kb))
    (hm : Match (envWd cfg lo off (y - x) m mh) lS m')
    (hso : SameOutside (InWritable (envWd cfg lo off (y - x) m mh) (SWd cfg lo off (y - x))) mh m')
    (hchk : lS.regions.length = 2 ∧ lS.mem.filter (fun x => x.r == 0) = swapWd cfg (y - x) ∧
      noCover lS.mem 1 (savedOffs cfg) = true ∧ lS.reg 2 = .ptr 1 0 ∧ lS.reg 8 = .ptr 1 cfg.fs) :
    Common cfg m m' ∧ NetItems m m' k D n j (dec m D k + x) (dec m D k + y) (kb + 1) := by
  obtain ⟨hr, hw0, hk, h2, h8⟩ := hchk
  obtain ⟨Gc, hinv, hs⟩ := hi
  have hd : dec m D k + y - (dec m D k + x) = y - x := by omega
  have hs2 := sp_s0_kept hc hm (by simp [envWd, entryEnv, Env.base]) h2 h8
  rw [← hd] at hm hw0 hso
  have := stepWd h hc (by omega) (pos_lt_len hlo hn hy) hkb hs hbase hm hr hw0 hk hso hs2.1 hs2.2
  exact ⟨this.1, Gc, hinv, this.2⟩

/-! ## Branches on the order bytes -/

/-- A word of the leaf that translates to the order at position `p` (`trSym`; a known order
as its number) is `w (sg … p)`. -/
theorem sym_ord {fr : Nat} {regs slots : List (Nat × NT)} {red : Nat → Option Nat} {env : Env}
    {s : Sym} {p : Nat} (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh (regs.map fun q => (q.1, q.2.eval m k D n j)))
    (hs : SlotsAre mh (frame cfg m) (slots.map fun q => (q.1, q.2.eval m k D n j)))
    (hb : ∀ x, env.byte0 fr x = (mh.mem (frame cfg m + w x)).getD 0)
    (hred : ∀ p v, red p = some v → sg m D k n j p = v) (hl : LoopOk m k D) (hlen : len m < 2 ^ 26)
    (ht : trSym fr regs slots red s = some (NT.lin id red (.ord p))) :
    s.eval env = w (sg m D k n j p) := by
  have hregs : ∀ i t, i < 32 → (i, t) ∈ regs → env.vars i = NT.eval m k D n j t :=
    fun i t hi ht => (hv i hi).trans (hr.get (List.mem_map.2 ⟨(i, t), ht, rfl⟩))
  have hslots : ∀ off t, (off, t) ∈ slots → (Sym.init fr off 8).eval env = NT.eval m k D n j t :=
    fun off t ht => init_frame hb (hs.get (List.mem_map.2 ⟨(off, t), ht, rfl⟩))
  rw [trSym_eval hregs hslots hred hl hlen ht, NT.lin_eval (sub := id) (fun _ => rfl) hred hl]; rfl

/-- `bltu`/`bgeu` on two order bytes: their order. -/
theorem ord_cmp {env : Env} {a b : Sym} {p q : Nat}
    (ha : a.eval env = w (sg m D k n j p)) (hb : b.eval env = w (sg m D k n j q))
    (hn8 : n ≤ 8) (hp : p < n) (hq : q < n) :
    SBool.eval env (.ltu a b) = decide (sg m D k n j p < sg m D k n j q) ∧
      SBool.eval env (.geu a b) = !decide (sg m D k n j p < sg m D k n j q) := by
  have := ord_ult ha hb hn8 hp hq
  simp only [SBool.eval, this, and_self]

/-! ## The swap loop's registers -/

/-- The swap loop's register one byte further. -/
theorem swp_reg_next {env : Env} {lS : SState} {lo off c x kb : Nat} (hm : Match env lS m')
    (hr32 : lo < 32) (hl : lS.reg lo = .ptr 0 (c : Int))
    (henv : env.base 0 = mh.reg (Fin.ofNat 32 lo) - w off)
    (hr1 : mh.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * (dec m D k + x) + off + kb)) (hc : c = off + 1) :
    m'.reg (Fin.ofNat 32 lo) = ptr m + w (cfg.E * (dec m D k + x) + off + (kb + 1)) := by
  rw [ZesuExec.Fn.Rotate.reg_at hm lo hr32, hl, Sym.eval_ptr, henv, hr1, sub_off, hc]
  rw [BitVec.ofInt_natCast, add_w_add]; congr 2; omega

/-- Position `b ≤ n` of the range (`b = n`: one past its end) is at most `len`. -/
theorem pos_le_len (hlo : LoopOk m k D) (hn : RangeN m k D n) {b : Nat} (hb : b ≤ n) :
    dec m D k + b ≤ len m := by
  have := dec_le_len hlo; unfold RangeN at hn; omega

/-- Two addresses at bytes of the range (or one past it) as numbers. -/
theorem item_toNat (h : Pre cfg m) (hlo : LoopOk m k D) (hn : RangeN m k D n) {b o : Nat}
    (hb : b ≤ n) (ho : o ≤ 8 * cfg.E) :
    (ptr m + w (cfg.E * (dec m D k + b) + o)).toNat = (ptr m).toNat + (cfg.E * (dec m D k + b) + o) := by
  have hfit := (pre_ram h).2
  unfold Layout.ramHi at hfit
  have h2 := pos_le_len hlo hn hb
  have hl := len_lt h
  apply toNat_add_ofNat
  have : cfg.E * (dec m D k + b) ≤ cfg.E * len m := Nat.mul_le_mul_left _ h2
  simp only [cfgE] at *; omega

/-- The gap between the swap loop's register (byte `kb` of position `a`, plus `off`) and an item
address (`b ≤ n`). -/
theorem swp_gap (h : Pre cfg m) (hlo : LoopOk m k D) (hn : RangeN m k D n) {a b off kb o₂ : Nat}
    {r s : Word} (hr : r = ptr m + w (cfg.E * (dec m D k + a) + off + kb))
    (hs : s = ptr m + w (cfg.E * (dec m D k + b) + o₂)) (ha : a < n) (hoff : off + kb ≤ 8 * cfg.E)
    (hb : b ≤ n) (hab : cfg.E * a + (off + kb) ≤ cfg.E * b + o₂) (ho₂ : o₂ ≤ cfg.E) :
    (s - r).toNat = cfg.E * b + o₂ - (cfg.E * a + (off + kb)) := by
  subst hr hs
  have hfit := (pre_ram h).2
  unfold Layout.ramHi at hfit
  have h2 := pos_le_len hlo hn hb
  have hl := len_lt h
  have : cfg.E * (dec m D k + b) ≤ cfg.E * len m := Nat.mul_le_mul_left _ h2
  rw [Nat.add_assoc, BitVec.toNat_sub, item_toNat h hlo hn (Nat.le_of_lt ha) hoff,
    item_toNat h hlo hn hb (by omega)]
  simp only [cfgE, Nat.mul_add] at *
  have e : 2 ^ 64 - ((ptr m).toNat + (104 * dec m D k + 104 * a + (off + kb))) +
      ((ptr m).toNat + (104 * dec m D k + 104 * b + o₂)) =
      2 ^ 64 + (104 * b + o₂ - (104 * a + (off + kb))) := by omega
  rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- The swap loop's end test: the register one byte further against an item address. -/
theorem swp_test (h : Pre cfg m) (hlo : LoopOk m k D) (hn : RangeN m k D n) {a b o₁ o₂ c : Nat}
    {r s : Word} (hr : r = ptr m + w (cfg.E * (dec m D k + a) + o₁))
    (hs : s = ptr m + w (cfg.E * (dec m D k + b) + o₂)) (ha : a < n) (hb : b ≤ n)
    (ho₁ : o₁ + c ≤ 8 * cfg.E) (ho₂ : o₂ ≤ cfg.E) :
    (r + w c = s) ↔ cfg.E * a + o₁ + c = cfg.E * b + o₂ := by
  subst hr hs
  rw [add_w_add]
  constructor
  · intro e
    have e2 := congrArg BitVec.toNat e
    rw [Nat.add_assoc, item_toNat h hlo hn (Nat.le_of_lt ha) (by omega), item_toNat h hlo hn hb (by omega)] at e2
    simp only [cfgE, Nat.mul_add] at *; omega
  · intro e; congr 2; simp only [cfgE, Nat.mul_add] at *; omega

/-- The swap loop's test as the leaf states it: region 0's base (the loop register minus `off`)
plus `ci` against an item address. -/
theorem swp_cond {lo off x b o₂ c kb : Nat} {ci : Int} {hiv : Word} (h : Pre cfg m)
    (hlo : LoopOk m k D) (hn : RangeN m k D n) (hx : x < n) (hb : b ≤ n)
    (hbase : mh.reg (Fin.ofNat 32 lo) - w off = ptr m + w (cfg.E * (dec m D k + x) + kb))
    (hhi : hiv = ptr m + w (cfg.E * (dec m D k + b) + o₂)) (hkb : kb < cfg.E) (hc : c ≤ 7 * cfg.E + 1)
    (ho₂ : o₂ ≤ cfg.E) (hci : ci = (c : Int)) :
    (mh.reg (Fin.ofNat 32 lo) - w off + BitVec.ofInt 64 ci = hiv) ↔
      cfg.E * x + kb + c = cfg.E * b + o₂ := by
  rw [hbase, hci, BitVec.ofInt_natCast]
  exact swp_test h hlo hn rfl hhi hx hb (by omega) ho₂

/-! ## Orders known on a path -/

/-- `redOf`, refined at two positions `x`, `y` where the path knows `sg y < sg x` (the second
comparison of a swap is reached): a value of `x`'s `reach` that some value of `y`'s is below,
and the converse; one such value each is known (the compiler then keeps it as a constant). -/
def redPair (n j x y : Nat) (p : Nat) : Option Nat :=
  let rx := reach ((network n).take j) x
  let ry := reach ((network n).take j) y
  if p = y then
    match ry.filter (fun b => rx.any (b < ·)) with
    | [v] => some v
    | _ => redOf n j p
  else if p = x then
    match rx.filter (fun a => ry.any (· < a)) with
    | [v] => some v
    | _ => redOf n j p
  else redOf n j p

theorem redPair_ok {x y : Nat} (hlt : sg m D k n j y < sg m D k n j x) :
    ∀ p v, redPair n j x y p = some v → sg m D k n j p = v := by
  intro p v h
  have hx : sg m D k n j x ∈ reach ((network n).take j) x := runNet_mem_reach _ _ x
  have hy : sg m D k n j y ∈ reach ((network n).take j) y := runNet_mem_reach _ _ y
  unfold redPair at h
  simp only at h
  split at h
  · next hp =>
    subst hp
    have hm : sg m D k n j p ∈ (reach ((network n).take j) p).filter
        (fun b => (reach ((network n).take j) x).any (b < ·)) :=
      List.mem_filter.mpr ⟨hy, List.any_eq_true.mpr ⟨_, hx, by simpa using hlt⟩⟩
    split at h
    · next l v' hl => rw [hl] at hm; simp only [Option.some.injEq] at h; subst h; simpa using hm
    · exact redOf_ok p v h
  · split at h
    · next hp =>
      subst hp
      have hm : sg m D k n j p ∈ (reach ((network n).take j) p).filter
          (fun a => (reach ((network n).take j) y).any (· < a)) :=
        List.mem_filter.mpr ⟨hx, List.any_eq_true.mpr ⟨_, hy, by simpa using hlt⟩⟩
      split at h
      · next l v' hl => rw [hl] at hm; simp only [Option.some.injEq] at h; subst h; simpa using hm
      · exact redOf_ok p v h
    · exact redOf_ok p v h

/-! ## Values that do not depend on the network or its swaps -/

/-- No order byte in the list: its values are the same for every network and swap count. -/
def noOrd (l : List (Nat × NT)) : Bool := l.all fun p => match p.2 with | .ord _ => false | _ => true

theorem NT.eval_nj {t : NT} (h : (match t with | .ord _ => false | _ => true) = true) (n' j' : Nat) :
    NT.eval m k D n j t = NT.eval m k D n' j' t := by
  cases t <;> first | rfl | simp at h

theorem regsAre_nj {n' j' : Nat} : ∀ {l : List (Nat × NT)}, noOrd l = true →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k D n j)) →
    RegsAre mh (l.map fun p => (p.1, p.2.eval m k D n' j'))
  | [], _, _ => trivial
  | (r, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [noOrd, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_nj hl.1]; exact h1, regsAre_nj hl.2 h2⟩

theorem slotsOk_nj {n' j' : Nat} : ∀ {l : List (Nat × NT)}, noOrd l = true →
    SlotsOk m mh k D n j l → SlotsOk m mh k D n' j' l
  | [], _, _ => trivial
  | (o, t) :: l, hl, ⟨h1, h2⟩ => by
    simp only [noOrd, List.all_cons, Bool.and_eq_true] at hl
    exact ⟨by rw [← NT.eval_nj hl.1]; exact h1, slotsOk_nj hl.2 h2⟩

end

end ZesuExec.Fn.SortBlock.C10553
