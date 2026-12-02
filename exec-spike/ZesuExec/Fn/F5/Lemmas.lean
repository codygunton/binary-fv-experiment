import ZesuExec.Fn.F5.Regions

/-!
# Lemmas of the F5 proof (`toOwnedSlice` for element size `eb`), over any image

The text of `Fn/F4/Lemmas.lean` (which F4 and F5 shared), generic in the image `img` and the
allocator `A : AllocContract img` (programme plan S38.5). `Entry img eb A L items m` names the
facts of `PreG`. The entry environment `env0 m`, its extensions `EnvOk`, the invariant `Inv`
(changes stay in `Allowed`, bytes survive), and `run_reaches_of_sub`: `run_reaches'` for a run
evaluated over a sub-image.
-/

namespace ZesuExec.Fn.F5
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn.ToOwned

/-- The entry facts of `PreG`, with names. -/
structure Entry {img : Image} (eb : Nat) (A : AllocContract img) (L : List (Word × Nat))
    (items : List Byte) (m : Machine) : Prop where
  ro : RodataLoaded img m
  stack : StackOk m 112
  ra : RetAligned m
  resRam : RamRange (m.reg 10) 24
  resAl : (m.reg 10).toNat % 8 = 0
  resP : Present m (m.reg 10) 24
  hdrRam : RamRange (m.reg 11) 24
  hdrAl : (m.reg 11).toNat % 8 = 0
  hdr : HeaderIs m (m.reg 11) (listPtr m) (listLen m) (listCap m)
  nc : (listLen m).toNat ≤ (listCap m).toNat
  itemsLen : items.length = (listLen m).toNat * eb
  p0 : 0 < (listPtr m).toNat
  buf : 0 < (listCap m).toNat →
    RamRange (listPtr m) ((listCap m).toNat * eb) ∧ (listPtr m, (listCap m).toNat * eb) ∈ L
  items : BytesAt m (listPtr m) items
  aoRam : RamRange (m.reg 12) 16
  aoAl : (m.reg 12).toNat % 8 = 0
  aoCtx : (m.load (m.reg 12) 8).isSome
  aoVt : m.load (m.reg 12 + 8) 8 = some (BitVec.ofNat 64 vtable)
  scr : Present m scratch 8
  heap : A.Heap L m
  d_rh : Apart (m.reg 10) 24 (m.reg 11) 24
  d_ra : Apart (m.reg 10) 24 (m.reg 12) 16
  d_rs : Apart (m.reg 10) 24 (m.reg 2 - 112) 112
  d_rx : Apart (m.reg 10) 24 scratch 8
  d_ha : Apart (m.reg 11) 24 (m.reg 12) 16
  d_hs : Apart (m.reg 11) 24 (m.reg 2 - 112) 112
  d_hx : Apart (m.reg 11) 24 scratch 8
  d_as : Apart (m.reg 12) 16 (m.reg 2 - 112) 112
  d_ax : Apart (m.reg 12) 16 scratch 8
  d_sx : Apart (m.reg 2 - 112) 112 scratch 8
  dbuf : 0 < (listCap m).toNat →
    Apart (listPtr m) ((listCap m).toNat * eb) (m.reg 10) 24 ∧
    Apart (listPtr m) ((listCap m).toNat * eb) (m.reg 11) 24 ∧
    Apart (listPtr m) ((listCap m).toNat * eb) (m.reg 12) 16 ∧
    Apart (listPtr m) ((listCap m).toNat * eb) (m.reg 2 - 112) 112 ∧
    Apart (listPtr m) ((listCap m).toNat * eb) scratch 8
  priv : ∀ a, InRange (m.reg 10) 24 a ∨ InRange (m.reg 11) 24 a ∨ InRange (m.reg 12) 16 a ∨
    InRange (m.reg 2 - 112) 112 a ∨ InRange scratch 8 a → ¬ A.Priv L a

theorem Entry.of_pre {img : Image} {eb : Nat} {A : AllocContract img} {L : List (Word × Nat)}
    {items : List Byte} {m : Machine} (h : PreG img eb A L items m) : Entry eb A L items m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

theorem present_of_load {m : Machine} {a v : Word} {n : Nat} (h : m.load a n = some v)
    (hn : n ≤ 8) : ∀ t < n, (m.mem (a + BitVec.ofNat 64 t)).isSome := by
  intro t ht; rw [load_bytes h hn t ht]; rfl

/-- The read-only bytes of an image with `Image.RoRange` lie below RAM. -/
theorem rodata_low {img : Image} [Image.RoRange img] {a b : Nat}
    (h : img.rodataByte? a = some b) : a < Layout.ramLo := by
  have := (Image.RoRange.range h).2; unfold Layout.rodataHi at this; unfold Layout.ramLo; omega

theorem scratch_toNat (j : Nat) (hj : j < 8) :
    (scratch + BitVec.ofNat 64 j).toNat = Layout.extraParams + j := by
  simp [scratch, Layout.extraParams]; omega

/-- The bytes of a region no write of `S` overlaps in `[lo, hi)` are the initial ones. -/
theorem bytes_kept {env : Env} {S : SState} {mf : Machine} {r lo hi : Nat} (hm : Match env S mf)
    (hr : r < S.regions.length)
    (hnw : S.mem.all (fun w => !(w.r == r && decide (w.off < hi) && decide (lo < w.off + w.n))) = true) :
    ∀ j, lo ≤ j → j < hi → j < env.size r →
      mf.mem (env.base r + BitVec.ofNat 64 j) = some (env.byte0 r j) := by
  intro j h1 h2 hj
  rw [hm.mem r j hr hj]
  have : S.mem.find? (·.covers r j) = none := List.find?_eq_none.mpr fun w hw => by
    have := List.all_eq_true.mp hnw w hw
    simp only [Write.covers, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq,
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true] at this ⊢
    intro hr'; exact this ⟨hr'.1.1, by omega⟩ (by omega)
  simp [memByte, this]

/-- `run_reaches'` for a run evaluated over `ev`, of a machine over any `img` containing `ev`. -/
theorem run_reaches_of_sub {ev img : Image} (hev : ev.Sub img) {cuts : List Nat} {fuel pc : Nat}
    {S : SState} {ls : List Leaf} {env : Env} {m : Machine} {b : Nat} {Q : Machine → Prop}
    (h : run ev cuts fuel pc S = some ls) (hwf : Env.WF env S) (hm : Match env S m)
    (hpc : m.pc.toNat = pc) (hro : RodataLoaded img m)
    (hleaf : ∀ l ∈ ls, (∀ c ∈ l.conds, c.eval env = true) →
      (∀ o ∈ l.obligs, o.holds env) ∧ l.S.steps - S.steps ≤ b ∧
      ∀ m', Match env l.S m' → ExitOk env l.exit m' → SameOutside (InWritable env S) m m' →
        Preserved m m' → Reaches img (b - (l.S.steps - S.steps)) Q m') :
    Reaches img b Q m := by
  obtain ⟨l, hl, hc, hr⟩ := run_sound_of_sub hev h hwf hm hpc hro
  obtain ⟨hob, hb, hk⟩ := hleaf l hl hc
  obtain ⟨m', hrun, hm', hex, hfr⟩ := hr hob
  obtain ⟨k, m'', hk', hrun', hQ⟩ := hk m' hm' hex hfr hrun.preserved
  exact ⟨_, m'', by omega, hrun.trans hrun', hQ⟩

section
variable {img : Image} {eb : Nat} {A : AllocContract img} {L : List (Word × Nat)}
  {items : List Byte} {m : Machine}

/-- The entry environment. -/
abbrev env0 (m : Machine) : Env := entryEnv m ((shape m).map (·.1))

theorem Entry.sp (E : Entry eb A L items m) : (m.reg 2).toNat ≥ Layout.ramLo + 112 ∧
    (m.reg 2).toNat ≤ Layout.ramHi ∧ (m.reg 2).toNat % 16 = 0 :=
  ⟨E.stack.2.1, E.stack.2.2.1, E.stack.1⟩

theorem sp96 (E : Entry eb A L items m) : (m.reg 2 - 96).toNat = (m.reg 2).toNat - 96 := by
  have := E.sp.1; unfold Layout.ramLo at this
  rw [BitVec.toNat_sub]; simp; omega

theorem sp112 (E : Entry eb A L items m) : (m.reg 2 - 112).toNat = (m.reg 2).toNat - 112 := by
  have := E.sp.1; unfold Layout.ramLo at this
  rw [BitVec.toNat_sub]; simp; omega

theorem Entry.wf (E : Entry eb A L items m) : Env.WF (env0 m) S0 := by
  obtain ⟨hlo, hhi, hal⟩ := E.sp
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have h96 := sp96 E; have h112 := sp112 E
  have := E.resRam; have := E.hdrRam; have := E.aoRam
  have := E.d_rh; have := E.d_ra; have := E.d_rs; have := E.d_ha; have := E.d_hs; have := E.d_as
  simp only [RamRange, Apart, Layout.ramLo, Layout.ramHi, h112] at *
  refine entry_wf (shape m) ?_ ?_
  · simp only [shape, List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;>
      simp [RegionOk, frameR, resultR, headerR, allocObjR, Machine.writable, Machine.readable,
        Machine.inRange, Layout.ramLo, Layout.ramHi, Layout.rodataLo, Layout.rodataHi,
        Layout.inputLo, Layout.inputHi, E.resAl, E.hdrAl, E.aoAl] <;> omega
  · simp [shape, Fn.Disjoint]; omega

theorem Entry.match (E : Entry eb A L items m) : Match (env0 m) S0 m := by
  obtain ⟨hlo, hhi, hal⟩ := E.sp
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  obtain ⟨hp, hn, hc⟩ := E.hdr
  refine entry_match (fun i hi s hs => ?_) (fun r j hr hj => ?_) ?_
  · simp only [ov] at hs
    split at hs
    · next h => cases hs; have : i = 2 := Fin.ext h; subst this
                simp [Sym.eval, Env.base, entryEnv, shape, BitVec.sub_add_cancel]
    · split at hs
      · next h => cases hs; have : i = 10 := Fin.ext h; subst this
                  simp [Sym.eval, Env.base, entryEnv, shape]
      · split at hs
        · next h => cases hs; have : i = 11 := Fin.ext h; subst this
                    simp [Sym.eval, Env.base, entryEnv, shape]
        · split at hs
          · next h => cases hs; have : i = 12 := Fin.ext h; subst this
                      simp [Sym.eval, Env.base, entryEnv, shape]
          · simp at hs
  · simp only [List.length_cons, List.length_nil] at hr
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl | rfl | rfl <;> simp [Env.size, Env.base, entryEnv, shape] at hj ⊢
    · have := E.stack.2.2.2 (16 + j) (by omega)
      rwa [show m.reg 2 - BitVec.ofNat 64 112 + BitVec.ofNat 64 (16 + j) = m.reg 2 - 96 + BitVec.ofNat 64 j by
        bv_omega] at this
    · exact E.resP j hj
    · rcases (show j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) by omega) with h | h | h
      · exact present_of_load hp (by decide) j h
      · have := present_of_load hn (by decide) (j - 8) (by omega)
        rwa [show m.reg 11 + 8 + BitVec.ofNat 64 (j - 8) = m.reg 11 + BitVec.ofNat 64 j by
          bv_omega] at this
      · have := present_of_load hc (by decide) (j - 16) (by omega)
        rwa [show m.reg 11 + 16 + BitVec.ofNat 64 (j - 16) = m.reg 11 + BitVec.ofNat 64 j by
          bv_omega] at this
    · rcases (show j < 8 ∨ (8 ≤ j ∧ j < 16) by omega) with h | h
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp E.aoCtx
        exact present_of_load hv (by decide) j h
      · have := present_of_load E.aoVt (by decide) (j - 8) (by omega)
        rwa [show m.reg 12 + 8 + BitVec.ofNat 64 (j - 8) = m.reg 12 + BitVec.ofNat 64 j by
          bv_omega] at this
  · intro k hk t ht
    simp [known] at hk; subst hk
    have := load_bytes E.aoVt (by decide) t ht
    rw [show m.reg 12 + 8 + BitVec.ofNat 64 t = m.reg 12 + BitVec.ofNat 64 (8 + t) by bv_omega] at this
    simp [Env.byte0, entryEnv, shape, this, Sym.eval]

theorem Entry.cap (E : Entry eb A L items m) : (Sym.init 2 16 8).eval (env0 m) = listCap m := by
  have := E.hdrRam; unfold RamRange Layout.ramHi at this
  exact init_eval_load (by simp [shape]) (by simpa [shape] using E.hdr.2.2) (by simp [shape]; omega)

theorem Entry.len (E : Entry eb A L items m) : (Sym.init 2 8 8).eval (env0 m) = listLen m := by
  have := E.hdrRam; unfold RamRange Layout.ramHi at this
  exact init_eval_load (by simp [shape]) (by simpa [shape] using E.hdr.2.1) (by simp [shape]; omega)

theorem Entry.ptr (E : Entry eb A L items m) : (Sym.init 2 0 8).eval (env0 m) = listPtr m := by
  have := E.hdrRam; unfold RamRange Layout.ramHi at this
  exact init_eval_load (by simp [shape]) (by simpa [shape] using E.hdr.1) (by simp [shape]; omega)

theorem Entry.ctx (E : Entry eb A L items m) :
    (Sym.init 3 0 8).eval (env0 m) = wordAt m (m.reg 12) := by
  have := E.aoRam; unfold RamRange Layout.ramHi at this
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp E.aoCtx
  have : wordAt m (m.reg 12) = v := by simp [wordAt, hv]
  rw [this]
  exact init_eval_load (by simp [shape]) (by simpa [shape] using hv) (by simp [shape]; omega)

/-- An environment that extends the entry environment (`env0` with fresh variables). -/
structure EnvOk (m : Machine) (env : Env) : Prop where
  vars : ∀ i : Fin 32, env.vars i.val = m.reg i
  base0 : env.base 0 = m.reg 2 - 96
  size0 : env.size 0 = 96
  base1 : env.base 1 = m.reg 10
  size1 : env.size 1 = 24
  mem1 : ∀ j, env.mem0 1 j = (m.mem (m.reg 10 + BitVec.ofNat 64 j)).getD 0
  base2 : env.base 2 = m.reg 11
  size2 : env.size 2 = 24
  mem2 : ∀ j, env.mem0 2 j = (m.mem (m.reg 11 + BitVec.ofNat 64 j)).getD 0
  mem3 : ∀ j, env.mem0 3 j = (m.mem (m.reg 12 + BitVec.ofNat 64 j)).getD 0
  base3 : env.base 3 = m.reg 12
  size3 : env.size 3 = 16
  len : env.regions.length = 4

theorem envOk0 (m : Machine) : EnvOk m (env0 m) where
  vars i := by simp [entryEnv]
  base0 := by simp [entryEnv, Env.base, shape]
  size0 := by simp [entryEnv, Env.size, shape]
  base1 := by simp [entryEnv, Env.base, shape]
  size1 := by simp [entryEnv, Env.size, shape]
  mem1 j := by simp [entryEnv, shape]
  base2 := by simp [entryEnv, Env.base, shape]
  size2 := by simp [entryEnv, Env.size, shape]
  mem2 j := by simp [entryEnv, shape]
  mem3 j := by simp [entryEnv, shape]
  base3 := by simp [entryEnv, Env.base, shape]
  size3 := by simp [entryEnv, Env.size, shape]
  len := by simp [entryEnv, shape]

theorem EnvOk.setVars {env : Env} (h : EnvOk m env) {F : Nat} (hF : 32 ≤ F)
    (f : Nat → Word) : EnvOk m (env.setVars F f) where
  vars i := by simp [Env.setVars, show ¬ F ≤ i.val by omega, h.vars i]
  base0 := h.base0
  size0 := h.size0
  base1 := h.base1
  size1 := h.size1
  mem1 := h.mem1
  base2 := h.base2
  size2 := h.size2
  mem2 := h.mem2
  mem3 := h.mem3
  base3 := h.base3
  size3 := h.size3
  len := h.len

theorem EnvOk.init_eq {env : Env} (he : EnvOk m env) (r off n : Nat) (hr : r = 2 ∨ r = 3) :
    (Sym.init r off n).eval env = (Sym.init r off n).eval (env0 m) := by
  have : env.byte0 r = (env0 m).byte0 r := by
    funext j; simp only [Env.byte0]
    rcases hr with rfl | rfl
    · rw [he.mem2]; simp [entryEnv, shape]
    · rw [he.mem3]; simp [entryEnv, shape]
  simp only [Sym.eval, this]

/-- A run that never wrote the header leaves it as at entry. -/
theorem Entry.header_same (E : Entry eb A L items m) {env : Env} {S : SState} {mf : Machine}
    (he : EnvOk m env) (hm : Match env S mf) (hr : 2 < S.regions.length)
    (hnw : S.mem.all (fun w => w.r != 2) = true) :
    HeaderIs mf (m.reg 11) (listPtr m) (listLen m) (listCap m) := by
  have hsame := region_same (m := m) hm hr hnw (by
    intro j hj
    rw [he.size2] at hj
    rw [he.mem2, he.base2]
    obtain ⟨hp, hn, hc⟩ := E.hdr
    rcases (show j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) by omega) with h | h | h
    · rw [load_bytes hp (by decide) j h]; rfl
    · have := load_bytes hn (by decide) (j - 8) (by omega)
      rw [show m.reg 11 + 8 + BitVec.ofNat 64 (j - 8) = m.reg 11 + BitVec.ofNat 64 j by bv_omega] at this
      rw [this]; rfl
    · have := load_bytes hc (by decide) (j - 16) (by omega)
      rw [show m.reg 11 + 16 + BitVec.ofNat 64 (j - 16) = m.reg 11 + BitVec.ofNat 64 j by bv_omega] at this
      rw [this]; rfl)
  rw [he.base2, he.size2] at hsame
  obtain ⟨hp, hn, hc⟩ := E.hdr
  have h0 : mf.load (m.reg 11) 8 = m.load (m.reg 11) 8 :=
    load_congr fun t ht => hsame t (by omega)
  have h8 : mf.load (m.reg 11 + 8) 8 = m.load (m.reg 11 + 8) 8 := load_congr fun t ht => by
    rw [show m.reg 11 + 8 + BitVec.ofNat 64 t = m.reg 11 + BitVec.ofNat 64 (8 + t) by bv_omega]
    exact hsame (8 + t) (by omega)
  have h16 : mf.load (m.reg 11 + 16) 8 = m.load (m.reg 11 + 16) 8 := load_congr fun t ht => by
    rw [show m.reg 11 + 16 + BitVec.ofNat 64 t = m.reg 11 + BitVec.ofNat 64 (16 + t) by bv_omega]
    exact hsame (16 + t) (by omega)
  exact ⟨h0 ▸ hp, h8 ▸ hn, h16 ▸ hc⟩

/-- Result bytes `[lo, hi)` no write of the final state touched are as at entry. -/
theorem Entry.result_same (E : Entry eb A L items m) {env : Env} {S : SState} {mf : Machine}
    {lo hi : Nat} (he : EnvOk m env) (hm : Match env S mf) (hr : 1 < S.regions.length)
    (hhi : hi ≤ 24)
    (hnw : S.mem.all (fun w => !(w.r == 1 && decide (w.off < hi) && decide (lo < w.off + w.n))) = true) :
    SameBytes m mf (m.reg 10) lo hi := by
  intro j h1 h2
  have := bytes_kept hm hr hnw j h1 h2 (by rw [he.size1]; omega)
  rw [he.base1] at this; rw [this]
  simp only [Env.byte0]; rw [he.mem1]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (E.resP j (by omega))
  rw [hb]; rfl

/-- Loading from a region at the end of a run. -/
theorem region_load {env : Env} {S : SState} {mf : Machine} {r : Nat} {R : Region}
    (hwf : Env.WF env S) (hm : Match env S mf) (hR : S.regions[r]? = some R)
    (off n : Nat) (_hal : off % n = 0) (_hra : R.align % n = 0) (hb : off + n ≤ env.size r) :
    mf.load (env.base r + BitVec.ofNat 64 off) n = some ((readConst S r off n).eval env) :=
  load_cst hwf hm hR hb

/-- What the function may change (`Post`'s frame). -/
def Allowed (eb : Nat) (A : AllocContract img) (L : List (Word × Nat)) (m : Machine)
    (a : Word) : Prop :=
  InRange (m.reg 10) 24 a ∨ InRange (m.reg 11) 24 a ∨ InRange (m.reg 2 - 112) 112 a ∨
    InRange scratch 8 a ∨ A.Priv L a ∨
    (0 < (listCap m).toNat ∧ InRange (listPtr m) ((listCap m).toNat * eb) a)

/-- What holds of every machine along the run: changes stay in `Allowed`, bytes survive. -/
def Inv (eb : Nat) (A : AllocContract img) (L : List (Word × Nat)) (m mk : Machine) : Prop :=
  SameOutside (Allowed eb A L m) m mk ∧ Preserved m mk

theorem Inv.refl : Inv eb A L m m := ⟨fun _ _ => rfl, Preserved.refl m⟩

theorem Inv.ro [Image.RoRange img] (E : Entry eb A L items m) {mk : Machine}
    (h : Inv eb A L m mk) : RodataLoaded img mk :=
  RodataLoaded.preserved E.ro h.2 fun _ _ hb => rodata_low hb

theorem Inv.step {mk mf : Machine} {R : Word → Prop} (h : Inv eb A L m mk)
    (hfr : SameOutside R mk mf) (hR : ∀ a, R a → Allowed eb A L m a) (hp : Preserved mk mf) :
    Inv eb A L m mf :=
  ⟨fun a ha => (hfr a fun hr => ha (hR a hr)).trans (h.1 a ha), h.2.trans hp⟩

end

end ZesuExec.Fn.F5
