import ZesuExec.Fn.F5.Lemmas2
import ZesuExec.Fn.F0.Spec

/-!
# F5's calls and returns, over any image

The text of `Fn/F4/Lemmas.lean` (which F4 and F5 shared), generic in the image (programme plan
S38.5): the calls `alloc`, `free` (from `A : AllocContract img`), `memcpy` and `remap` (from
`F0.Contract img`) as reusable steps whose continuation is the next run, and the three outcomes at
a `ret` leaf.
-/

namespace ZesuExec.Fn.F5
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Fn.ToOwned

section
variable {img : Image} {eb : Nat} {A : AllocContract img} {L : List (Word × Nat)}
  {items : List Byte} {m : Machine}

/-! ## Calls -/

/-- The allocator's answer, as `alloc_spec` states it for a request of `g` bytes. -/
def AllocOut (A : AllocContract img) (L : List (Word × Nat)) (g : Nat) (m2 : Machine) : Prop :=
  (m2.reg 10 = 0 ∧ A.Heap L m2) ∨
  (m2.reg 10 ≠ 0 ∧ A.Heap (L ++ [(m2.reg 10, g)]) m2 ∧ RamRange (m2.reg 10) g ∧ Present m2 (m2.reg 10) g ∧
    (∀ a, InRange (m2.reg 10) g a → A.Priv L a) ∧ (∀ a, A.Priv (L ++ [(m2.reg 10, g)]) a → A.Priv L a))

/-- The four regions of every run. -/
abbrev Regs4 (S : SState) : Prop := S.regions = [frameR, resultR, headerR, allocObjR]

/-- A call of `alloc(ctx, sz, align, ret)` and the return from it. -/
theorem alloc_step (E : Entry eb A L items m) {env : Env} {S Sl : SState} {mk mc : Machine}
    {b F sz : Nat} {Q : Machine → Prop}
    (he : EnvOk m env) (hS : Regs4 S) (hSl : Regs4 Sl) (hmc : Match env Sl mc) (hwf : Env.WF env S)
    (hex : mc.pc.toNat = allocEntry) (hfr : SameOutside (InWritable env S) mk mc) (hp : Preserved mk mc)
    (hinv : Inv eb A L m mk) (hheap : A.Heap L mk) (hscr : ScratchSame m mk)
    (hitems : BytesAt mk (listPtr m) items) (hwfB : Sl.wfB F = true)
    (g11 : (mc.reg 11).toNat = sz) (hsz : 0 < sz ∧ sz < 2 ^ 63) (g12 : (mc.reg 12).toNat ≤ 4)
    (hra : RetAligned mc) (g2 : mc.reg 2 = m.reg 2 - 96)
    (k : ∀ m2, Match (env.setVars F fun i => m2.reg (Fin.ofNat 32 i)) (Sl.override (callOv Sl F none)) m2 →
      Env.WF (env.setVars F fun i => m2.reg (Fin.ofNat 32 i)) (Sl.override (callOv Sl F none)) →
      Returns mc m2 → Inv eb A L m m2 → ScratchSame m m2 → BytesAt m2 (listPtr m) items →
      AllocOut A L sz m2 → Reaches img b Q m2) :
    Reaches img (53 + b) Q mc := by
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  have hheapc : A.Heap L mc := A.heap_frame' L mk mc hheap (fun a ha => hfr a fun hw =>
    E.ownNotPriv (own a hw) ha) hp
  have hpre : A.Heap L mc ∧ 0 < (mc.reg 11).toNat ∧ (mc.reg 11).toNat < 2 ^ 63 ∧
      (mc.reg 12).toNat ≤ 4 ∧ StackOk mc 16 ∧ RetAligned mc ∧ CalleeFrameFree (A.Priv L) mc :=
    ⟨hheapc, by omega, by omega, g12, E.calleeStack (hinv.2.trans hp) g2, hra,
      E.calleeFree (fun _ h => h) g2⟩
  have hcall := Reaches.preserve (A.alloc_spec L mc (by simpa [allocEntry] using hex) hpre)
  refine Reaches.trans hcall fun m2 hpost => ?_
  obtain ⟨⟨hret, hfrA, hout⟩, hp2⟩ := hpost
  rw [g11] at hout
  have hcf : mc.reg 2 - 16 = m.reg 2 - 112 := by rw [g2]; bv_omega
  rw [hcf] at hfrA
  have hframe : ∀ r j, r < Sl.regions.length → j < env.size r →
      m2.mem (env.base r + BitVec.ofNat 64 j) = mc.mem (env.base r + BitVec.ofNat 64 j) := by
    intro r j hr hj
    have hr4 : r < 4 := by rw [hSl] at hr; simpa using hr
    refine hfrA _ fun h => ?_
    rcases h with h | h
    · exact E.regionNotPriv he hr4 hj h
    · exact E.calleeApart he r j hr4 hj h
  obtain ⟨hm2, hwf2⟩ := after_call_ov (F := F) (a0 := none) hmc (hwf.congr (hSl.trans hS.symm)) hwfB
    hret (fun s h => by simp at h) hframe
  have hinv2 : Inv eb A L m m2 := by
    refine (hinv.step hfr (fun a h => E.inWritable' he hS h) hp).step hfrA ?_ hp2
    intro a h
    rcases h with h | h
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact calleeAllowed h
  have hsame : ∀ x, ¬ A.Priv L x → ¬ InRange (m.reg 2 - 112) 16 x → ¬ Own m x →
      m2.mem x = mk.mem x :=
    fun x h1 h2 h3 => (hfrA x fun h => h.elim h1 h2).trans (hfr x fun hw => h3 (own x hw))
  refine k m2 hm2 hwf2 hret hinv2 (fun j hj => ?_) (fun i hi => ?_) hout
  · obtain ⟨h1, h2⟩ := E.scratchSafe hj
    rw [hsame _ h1 h2 (E.scratchNotOwn hj)]; exact hscr j hj
  · obtain ⟨hc, hin⟩ := E.itemsOld hi
    obtain ⟨h1, h2⟩ := E.oldSafe hc hin
    rw [hsame _ h1 h2 (E.oldNotOwn hc hin)]; exact hitems i hi

/-- A call of `free(ctx, p, c * eb, align, ret)` on the old buffer and the return from it. -/
theorem free_step (E : Entry eb A L items m) {env : Env} {S Sl : SState} {mk mc : Machine}
    {b F : Nat} {L' : List (Word × Nat)} {Q : Machine → Prop} (heb : 0 < eb)
    (he : EnvOk m env) (hS : Regs4 S) (hSl : Regs4 Sl) (hmc : Match env Sl mc) (hwf : Env.WF env S)
    (hex : mc.pc.toNat = freeEntry) (hfr : SameOutside (InWritable env S) mk mc) (hp : Preserved mk mc)
    (hinv : Inv eb A L m mk) (hc0 : 0 < (listCap m).toNat) (hheap : A.Heap L' mk)
    (hpriv : ∀ a, A.Priv L' a → A.Priv L a)
    (hmem : (listPtr m, (listCap m).toNat * eb) ∈ L') (hwfB : Sl.wfB F = true)
    (g11 : mc.reg 11 = listPtr m) (g12 : (mc.reg 12).toNat = (listCap m).toNat * eb)
    (g13 : (mc.reg 13).toNat ≤ 3) (hra : RetAligned mc) (g2 : mc.reg 2 = m.reg 2 - 96)
    (k : ∀ m2, Match (env.setVars F fun i => m2.reg (Fin.ofNat 32 i)) (Sl.override (callOv Sl F none)) m2 →
      Env.WF (env.setVars F fun i => m2.reg (Fin.ofNat 32 i)) (Sl.override (callOv Sl F none)) →
      Returns mc m2 → Inv eb A L m m2 →
      A.Heap (L'.erase (listPtr m, (listCap m).toNat * eb)) m2 →
      (∀ a, A.Priv (L'.erase (listPtr m, (listCap m).toNat * eb)) a →
        A.Priv L a ∨ InRange (listPtr m) ((listCap m).toNat * eb) a) →
      (∀ x, ¬ A.Priv L' x → ¬ InRange (listPtr m) ((listCap m).toNat * eb) x →
        ¬ InRange (m.reg 2 - 112) 16 x → ¬ Own m x → m2.mem x = mk.mem x) →
      Reaches img b Q m2) :
    Reaches img (42 + b) Q mc := by
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  have hcR := (E.buf hc0).1; unfold RamRange Layout.ramHi at hcR
  have hheapc : A.Heap L' mc := A.heap_frame' L' mk mc hheap (fun a ha => hfr a fun hw =>
    E.ownNotPriv (own a hw) (hpriv a ha)) hp
  have hpre : A.Heap L' mc ∧ (mc.reg 11, (mc.reg 12).toNat) ∈ L' ∧ 0 < (mc.reg 12).toNat ∧
      (mc.reg 12).toNat < 2 ^ 63 ∧ (mc.reg 13).toNat ≤ 4 ∧
      ((mc.reg 13).toNat ≤ 3 ∨ 8 < (mc.reg 12).toNat) ∧ StackOk mc 16 ∧ RetAligned mc ∧
      CalleeFrameFree (A.Priv L') mc ∧
      ∀ a, InRange (mc.reg 2 - 16) 16 a → ¬ InRange (mc.reg 11) (mc.reg 12).toNat a := by
    refine ⟨hheapc, ?_, ?_, ?_, by omega, .inl g13, E.calleeStack (hinv.2.trans hp) g2, hra,
      E.calleeFree hpriv g2, fun a ha hb => ?_⟩
    · rw [g11, g12]; exact hmem
    · rw [g12]; exact Nat.mul_pos hc0 heb
    · rw [g12]; omega
    · -- the callee frame is F5's stack area, which the old buffer avoids (`dbuf`)
      rw [g11, g12] at hb
      obtain ⟨-, -, -, ds, -⟩ := E.dbuf hc0
      have h112 := sp112 E
      have : (mc.reg 2 - 16).toNat = (m.reg 2).toNat - 112 := by
        rw [g2, BitVec.toNat_sub, sp96 E]; have := E.sp.1; unfold Layout.ramLo at this; simp; omega
      simp only [Apart, InRange, this, h112] at ds ha hb; omega
  have hcall := Reaches.preserve (A.free_spec L' mc (by simpa [freeEntry] using hex) hpre)
  refine Reaches.trans hcall fun m2 hpost => ?_
  obtain ⟨⟨hret, hfrF, hheap2, hpriv2⟩, hp2⟩ := hpost
  rw [g11, g12] at hfrF hheap2 hpriv2
  have hcf : mc.reg 2 - 16 = m.reg 2 - 112 := by rw [g2]; bv_omega
  rw [hcf] at hfrF
  have hframe : ∀ r j, r < Sl.regions.length → j < env.size r →
      m2.mem (env.base r + BitVec.ofNat 64 j) = mc.mem (env.base r + BitVec.ofNat 64 j) := by
    intro r j hr hj
    have hr4 : r < 4 := by rw [hSl] at hr; simpa using hr
    refine hfrF _ fun h => ?_
    rcases h with h | h | h
    · exact E.regionNotPriv he hr4 hj (hpriv _ h)
    · exact E.regionNotOld he hc0 hr4 hj h
    · exact E.calleeApart he r j hr4 hj h
  obtain ⟨hm2, hwf2⟩ := after_call_ov (F := F) (a0 := none) hmc (hwf.congr (hSl.trans hS.symm)) hwfB
    hret (fun s h => by simp at h) hframe
  have hinv2 : Inv eb A L m m2 := by
    refine (hinv.step hfr (fun a h => E.inWritable' he hS h) hp).step hfrF ?_ hp2
    intro a h
    rcases h with h | h | h
    · exact .inr (.inr (.inr (.inr (.inl (hpriv a h)))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨hc0, h⟩))))
    · exact calleeAllowed h
  refine k m2 hm2 hwf2 hret hinv2 hheap2 (fun a h => (hpriv2 a h).imp_left (hpriv a)) fun x h1 h2 h3 h4 => ?_
  exact (hfrF x fun h => h.elim h1 fun h => h.elim h2 h3).trans (hfr x fun hw => h4 (own x hw))

/-- The `memcpy` call of the success path: the items go to the new block `p'`, the byte count
to the scratch word. -/
theorem copy_step (E : Entry eb A L items m) {env : Env} {S Sl : SState} {m2 mc : Machine} {b : Nat}
    {p' : Word} {Q : Machine → Prop} (heb : 0 < eb)
    (he : EnvOk m env) (hS : Regs4 S) (hSl : Regs4 Sl) (hwf : Env.WF env S) (hmc : Match env Sl mc)
    (hex : mc.pc.toNat = Layout.memcpyEntry) (hfr : SameOutside (InWritable env S) m2 mc)
    (hp : Preserved m2 mc) (hinv : Inv eb A L m m2) (hn0 : 0 < (listLen m).toNat)
    (hitemsP : BytesAt m2 (listPtr m) items)
    (hheap : A.Heap (L ++ [(p', (listLen m).toNat * eb)]) m2)
    (hram' : RamRange p' ((listLen m).toNat * eb))
    (hpres' : Present m2 p' ((listLen m).toNat * eb))
    (hblk : ∀ a, InRange p' ((listLen m).toNat * eb) a → A.Priv L a)
    (hpriv : ∀ a, A.Priv (L ++ [(p', (listLen m).toNat * eb)]) a → A.Priv L a)
    (g10 : mc.reg 10 = p') (g11 : mc.reg 11 = listPtr m)
    (g12 : mc.reg 12 = BitVec.ofNat 64 ((listLen m).toNat * eb)) (hra : RetAligned mc)
    (k : ∀ m3, Match env Sl m3 → Env.WF env Sl → m3.pc = (mc.reg 1 &&& ~~~(1 : Word)) →
      Inv eb A L m m3 → BytesAt m3 p' items →
      BytesAt m3 scratch (wordBytes (BitVec.ofNat 64 ((listLen m).toNat * eb))) →
      A.Heap (L ++ [(p', (listLen m).toNat * eb)]) m3 → Reaches img b Q m3) :
    Reaches img (3 + b) Q mc := by
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  have hnc := E.nc; have hlen := E.itemsLen
  have hc0 : 0 < (listCap m).toNat := by omega
  obtain ⟨hbR, hbL⟩ := E.buf hc0
  have hb := hbR; unfold RamRange Layout.ramHi Layout.ramLo at hb
  have hram := hram'; unfold RamRange Layout.ramHi Layout.ramLo at hram
  have hle : (listLen m).toNat * eb ≤ (listCap m).toNat * eb := Nat.mul_le_mul_right _ hnc
  have hpos : 0 < (listLen m).toNat * eb := Nat.mul_pos hn0 heb
  have hn32 : (listLen m).toNat * eb < 2 ^ 64 := by omega
  have r12 : (mc.reg 12).toNat = (listLen m).toNat * eb := by
    rw [g12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32]
  have hp2 := hinv.2.trans hp
  have hinP : ∀ i, i < items.length → InRange (listPtr m) ((listCap m).toNat * eb)
      (listPtr m + BitVec.ofNat 64 i) := fun i hi => (E.itemsOld hi).2
  have hitemsC : BytesAt mc (listPtr m) items := fun i hi => by
    rw [hfr _ fun hw => E.oldNotOwn hc0 (hinP i hi) (own _ hw)]; exact hitemsP i hi
  have hne : p' ≠ listPtr m := by
    intro e
    have hpr := hblk p' ⟨Nat.le_refl _, by omega⟩
    rw [e] at hpr
    exact A.priv_not_live L _ hpr ⟨_, hbL, by
      simp only [InRange]; have := Nat.mul_pos hc0 heb; omega⟩
  have hscrC : Present mc scratch 8 := fun j hj => hp2.1 _ (E.scr j hj)
  have hdom : ziskMemcpyDomain mc = true := by
    unfold ziskMemcpyDomain
    rw [g10, g11, g12]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨hra, by decide⟩, ?_⟩, .inr ?_⟩
    · unfold Machine.present
      exact readBytes_isSome_of fun t ht => by
        have := hscrC t ht
        rwa [show scratch + BitVec.ofNat 64 t = BitVec.ofNat 64 (Layout.extraParams + t) by
          simp only [scratch]; bv_omega] at this
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Machine.readable, Machine.inRange, Layout.ramLo, Layout.ramHi, Layout.rodataLo,
          Layout.rodataHi, Layout.inputLo, Layout.inputHi, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]; omega
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by
          rw [ofNat_toNat_add, hitemsC t (by rw [hlen]; exact ht)]; rfl
      · simp only [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi, Bool.and_eq_true,
          decide_eq_true_eq]; omega
      · unfold Machine.present
        exact readBytes_isSome_of fun t ht => by
          rw [ofNat_toNat_add]; exact hp.1 _ (hpres' t ht)
  have hcall := Reaches.preserve (memcpy_spec img mc (by simpa using hex) hdom)
  refine Reaches.trans hcall fun m3 hpost => ?_
  obtain ⟨hz, hp3⟩ := hpost
  have hz : ziskMemcpy mc = some m3 := hz
  have hdst : ∀ x, InRange (mc.reg 10) (mc.reg 12).toNat x → A.Priv L x := by
    intro x hx; rw [g10, r12] at hx; exact hblk x hx
  have hout : ∀ x, ¬ (InRange (mc.reg 10) (mc.reg 12).toNat x ∨ InRange scratch 8 x) →
      m3.mem x = mc.mem x :=
    fun x hx => memcpy_out hz (fun h => hx (.inl h)) (fun h => hx (.inr h))
  have hm3 : Match env Sl m3 := Match.congr_machine hmc (memcpy_reg hz) fun r j hr hj => by
    have hr4 : r < 4 := by rw [hSl] at hr; simpa using hr
    exact hout _ fun h => h.elim (fun h => E.regionNotPriv he hr4 hj (hdst _ h))
      (fun h => E.regionNotScratch he hr4 hj h)
  have hinv3 : Inv eb A L m m3 := by
    refine (hinv.step hfr (fun a h => E.inWritable' he hS h) hp).step (R := fun x =>
      InRange (mc.reg 10) (mc.reg 12).toNat x ∨ InRange scratch 8 x)
      (fun x hx => hout x hx) (fun x h => ?_) (memcpy_preserved hz)
    rcases h with h | h
    · exact .inr (.inr (.inr (.inr (.inl (hdst x h)))))
    · exact .inr (.inr (.inr (.inl h)))
  refine k m3 hm3 (hwf.congr (hSl.trans hS.symm)) (memcpy_eq hz ▸ rfl) hinv3 ?_ ?_ ?_
  · -- the items, copied
    intro i hi
    have hi' : i < (mc.reg 12).toNat := by rw [r12, ← hlen]; exact hi
    have hne' : mc.reg 10 ≠ mc.reg 11 := by rw [g10, g11]; exact hne
    have := memcpy_dst hz hi' hne'
      (by rw [g10, r12]; omega)
      (by rw [g11, r12]; omega)
      (by rw [g11]; intro h; obtain ⟨-, -, -, -, d⟩ := E.dbuf hc0
          have hin := hinP i hi
          simp only [Apart, InRange, scratch, Layout.extraParams, BitVec.toNat_ofNat, Nat.reduceMod,
            Nat.reducePow] at d h hin; omega)
    rw [g10, g11] at this
    rw [this]; exact hitemsC i hi
  · -- the byte count
    intro i hi
    have hi8 : i < 8 := by simpa [wordBytes] using hi
    have hin : InRange scratch 8 (scratch + BitVec.ofNat 64 i) := by
      simp only [InRange]; rw [scratch_toNat i hi8]; simp [scratch, Layout.extraParams]; omega
    have hsp := (E.scratchSafe hi8).1
    rw [show scratch = BitVec.ofNat 64 Layout.extraParams from rfl] at hsp hin ⊢
    rw [memcpy_scratch hz hi8 fun h => hsp (hdst _ h), g12]
    simp [wordBytes]
  · -- the heap
    refine A.heap_frame' _ m2 m3 hheap (fun a ha => ?_) (hp.trans (memcpy_preserved hz))
    rw [hout a fun h => ?_, hfr a fun hw => E.ownNotPriv (own a hw) (hpriv a ha)]
    rcases h with h | h
    · exact A.priv_not_live _ a ha ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        rw [g10, r12] at h; exact h⟩
    · exact E.priv a (.inr (.inr (.inr (.inr h)))) (hpriv a ha)

/-- The `remap` call (F0's contract over `img`, returns null) from the entry and the return
from it. -/
theorem remap_step [Image.RoRange img] (hF0 : F0.Contract img) (E : Entry eb A L items m)
    {Sl : SState} {mc : Machine} {b : Nat}
    {Q : Machine → Prop} (hSl : Regs4 Sl) (hmc : Match (env0 m) Sl mc)
    (hex : mc.pc.toNat = F0.entry) (hfr : SameOutside (InWritable (env0 m) S0) m mc)
    (hp : Preserved m mc) (hwfB : Sl.wfB 100 = true) (hra : RetAligned mc)
    (g2 : mc.reg 2 = m.reg 2 - 96)
    (k : ∀ m2, Match ((env0 m).setVars 100 fun i => m2.reg (Fin.ofNat 32 i))
        (Sl.override (callOv Sl 100 (some (.lit 0)))) m2 →
      Env.WF ((env0 m).setVars 100 fun i => m2.reg (Fin.ofNat 32 i))
        (Sl.override (callOv Sl 100 (some (.lit 0)))) →
      Returns mc m2 → Inv eb A L m m2 → A.Heap L m2 → ScratchSame m m2 →
      BytesAt m2 (listPtr m) items → Reaches img b Q m2) :
    Reaches img (9 + b) Q mc := by
  have own : ∀ a, InWritable (env0 m) S0 a → Own m a :=
    fun a h => E.inWritable2 (envOk0 m) rfl h
  have hinv1 : Inv eb A L m mc := Inv.refl.step hfr (fun a h => E.inWritable' (envOk0 m) rfl h) hp
  have hpre : F0.PreAt img mc := ⟨hinv1.ro E, E.calleeStack hp g2, hra⟩
  have hcall := Reaches.preserve (hF0 mc (by simpa [F0.entry] using hex) hpre)
  refine Reaches.trans hcall fun m2 hpost => ?_
  obtain ⟨⟨hret, ha0, hfrR⟩, hp2⟩ := hpost
  have hcf : mc.reg 2 - 16 = m.reg 2 - 112 := by rw [g2]; bv_omega
  rw [hcf] at hfrR
  obtain ⟨hm2, hwf2⟩ := after_call_ov (F := 100) (a0 := some (.lit 0)) hmc (E.wf.congr hSl)
    hwfB hret (fun s h => by cases h; rw [ha0]; rfl)
    (fun r j hr hj => hfrR _ (E.calleeApart (envOk0 m) r j (by rw [hSl] at hr; simpa using hr) hj))
  have hsame : ∀ x, ¬ InRange (m.reg 2 - 112) 16 x → ¬ Own m x → m2.mem x = m.mem x :=
    fun x h1 h2 => (hfrR x h1).trans (hfr x fun hw => h2 (own x hw))
  refine k m2 hm2 hwf2 hret (hinv1.step hfrR (fun a h => calleeAllowed h) hp2) ?_ ?_ ?_
  · exact A.heap_frame' L m m2 E.heap (fun a ha => hsame a
      (fun h => E.priv a (.inr (.inr (.inr (.inl ⟨h.1, by have := h.2; omega⟩)))) ha)
      (fun h => E.ownNotPriv h ha)) (hp.trans hp2)
  · intro j hj
    exact hsame _ (E.scratchSafe hj).2 (E.scratchNotOwn hj)
  · intro i hi
    obtain ⟨hc, hin⟩ := E.itemsOld hi
    obtain ⟨-, h2⟩ := E.oldSafe hc hin
    rw [hsame _ h2 (E.oldNotOwn hc hin)]; exact E.items i hi

/-- A `ret` leaf: the function returns, and its changes stay in `Allowed`. -/
theorem ret_leaf (E : Entry eb A L items m) {env : Env} {S Sf : SState} {mk mf : Machine}
    (he : EnvOk m env) (hS : Regs4 S) (hmf : Match env Sf mf)
    (hregs : (calleeSaved.filter (· ≠ 2)).all (fun i => Sf.reg i.val == .var i.val) = true)
    (hsp2 : Sf.reg 2 = .ptr 0 96)
    (hex : mf.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env)
    (hinv : Inv eb A L m mk) (hfr : SameOutside (InWritable env S) mk mf) (hp : Preserved mk mf) :
    Returns m mf ∧ Inv eb A L m mf :=
  ⟨returns_leaf hmf he.vars hregs
    (by rw [hsp2]; show env.base 0 + BitVec.ofInt 64 96 = m.reg 2
        rw [he.base0]; simp [BitVec.sub_add_cancel]) hex,
   hinv.step hfr (fun a h => E.inWritable' he hS h) hp⟩

/-- The return obligation of a `ret` leaf. -/
theorem ret_oblig (E : Entry eb A L items m) {env : Env} (he : EnvOk m env) :
    Oblig.holds env (.aligned (.bin .and (.var 1) (.lit 18446744073709551614)) 4) := by
  simpa [Oblig.holds, Sym.eval, BinOp.eval, show env.vars 1 = m.reg 1 from he.vars 1] using E.ra

/-! ## Final loads -/

theorem hdr_load {env : Env} {S : SState} {mf : Machine} (he : EnvOk m env) (hwf : Env.WF env S)
    (hm : Match env S mf) (hS : Regs4 S) (off : Nat) (hoff : off % 8 = 0 ∧ off + 8 ≤ 24) :
    mf.load (m.reg 11 + BitVec.ofNat 64 off) 8 = some ((readConst S 2 off 8).eval env) := by
  rw [← he.base2]
  exact load_cst hwf hm (R := headerR) (by rw [hS]; rfl) (by rw [he.size2]; exact hoff.2)

theorem res_load {env : Env} {S : SState} {mf : Machine} (he : EnvOk m env) (hwf : Env.WF env S)
    (hm : Match env S mf) (hS : Regs4 S) (off n : Nat) (hoff : off % n = 0 ∧ 8 % n = 0 ∧ off + n ≤ 24) :
    mf.load (m.reg 10 + BitVec.ofNat 64 off) n = some ((readConst S 1 off n).eval env) := by
  rw [← he.base1]
  exact load_cst hwf hm (R := resultR) (by rw [hS]; rfl) (by rw [he.size1]; exact hoff.2.2)

theorem HeaderIs.of_loads {mf : Machine} {hdr p n c : Word}
    (h0 : mf.load (hdr + BitVec.ofNat 64 0) 8 = some p) (h8 : mf.load (hdr + BitVec.ofNat 64 8) 8 = some n)
    (h16 : mf.load (hdr + BitVec.ofNat 64 16) 8 = some c) : HeaderIs mf hdr p n c := by
  refine ⟨?_, h8, h16⟩
  rwa [show hdr + BitVec.ofNat 64 0 = hdr by simp] at h0

theorem ResultImage.of_loads {m mf : Machine} {res p n : Word}
    (h0 : mf.load (res + BitVec.ofNat 64 0) 8 = some p) (h8 : mf.load (res + BitVec.ofNat 64 8) 8 = some n)
    (h16 : mf.load (res + BitVec.ofNat 64 16) 2 = some 0) (hk : SameBytes m mf res 18 24) :
    ResultImage m mf res p n := by
  refine ⟨?_, h8, h16, hk⟩
  rwa [show res + BitVec.ofNat 64 0 = res by simp] at h0

theorem eval_bytes2_0 (env : Env) : (Sym.bytes (.lit 0) 0 2).eval env = 0 := by
  show ofBytesLE (byteList (byteOf (BitVec.ofNat 64 0)) 0 2) = 0; decide

theorem eval_bytes2_2 (env : Env) : (Sym.bytes (.lit 2) 0 2).eval env = 2 := by
  show ofBytesLE (byteList (byteOf (BitVec.ofNat 64 2)) 0 2) = 2; decide

/-! ## The three outcomes at a `ret` leaf -/

/-- The bytes `[18, 24)` of the result (padding after the error code) are never written. -/
abbrev PadKept (Sf : SState) : Prop :=
  Sf.mem.all (fun w => !(w.r == 1 && decide (w.off < 24) && decide (18 < w.off + w.n))) = true

/-- A `ret` leaf of the success path: the result holds the new block `p'` and the length, the
header the old pointer with length and capacity 0. -/
theorem success_post (E : Entry eb A L items m) {env : Env} {S Sf : SState} {mk mf : Machine}
    {p' : Word} {e : Nat}
    (he : EnvOk m env) (hS : Regs4 S) (hSf : Regs4 Sf) (hwf : Env.WF env Sf) (hmf : Match env Sf mf)
    (hregs : (calleeSaved.filter (· ≠ 2)).all (fun i => Sf.reg i.val == .var i.val) = true)
    (hsp2 : Sf.reg 2 = .ptr 0 96)
    (hex : mf.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env)
    (h20 : readConst Sf 2 0 8 = .init 2 0 8) (h28 : readConst Sf 2 8 8 = .lit 0)
    (h216 : readConst Sf 2 16 8 = .lit 0) (h10 : (readConst Sf 1 0 8).eval env = p')
    (h18 : readConst Sf 1 8 8 = .init 2 8 8) (h116 : readConst Sf 1 16 2 = .bytes (.lit 0) 0 2)
    (hpad : PadKept Sf)
    (hinv : Inv eb A L m mk) (hfr : SameOutside (InWritable env S) mk mf) (hp : Preserved mk mf)
    (hn0 : 0 < (listLen m).toNat) (hp'0 : 0 < p'.toNat)
    (hp'ram : RamRange p' ((listLen m).toNat * eb))
    (hitems : BytesAt mk p' items)
    (hscr : BytesAt mk scratch (wordBytes (BitVec.ofNat 64 ((listLen m).toNat * eb))))
    (hheap : A.Heap (L.erase (listPtr m, (listCap m).toNat * eb) ++ [(p', (listLen m).toNat * eb)]) mk)
    (hpriv : ∀ a, A.Priv (L.erase (listPtr m, (listCap m).toNat * eb) ++ [(p', (listLen m).toNat * eb)]) a →
        A.Priv L a ∨ InRange (listPtr m) ((listCap m).toNat * eb) a)
    (hblk : ∀ a, InRange p' ((listLen m).toNat * eb) a → A.Priv L a) :
    PostG img eb A L items (BitVec.ofNat 64 e) m mf := by
  obtain ⟨hret, hinvf⟩ := ret_leaf E he hS hmf hregs hsp2 hex hinv hfr hp
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  have hc0 : 0 < (listCap m).toNat := by have := E.nc; omega
  have hn' : ¬ (listLen m).toNat = 0 := by omega
  refine ⟨hret, hinvf.1, ?_⟩
  show if (listLen m).toNat = 0 then _ else _
  rw [if_neg hn']
  refine .inl ⟨p', hp'0, hp'ram, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hfr _ fun hw => ?_]
    · exact hitems i hi
    · have hlen := E.itemsLen; have hb := E.lenBound
      have hram := hp'ram; unfold RamRange Layout.ramHi at hram
      have hin : InRange p' ((listLen m).toNat * eb) (p' + BitVec.ofNat 64 i) := by
        simp only [InRange]; rw [toNat_add_ofNat (by omega)]; omega
      exact E.ownNotPriv (own _ hw) (hblk _ hin)
  · refine HeaderIs.of_loads ?_ ?_ ?_
    · rw [hdr_load he hwf hmf hSf 0 (by decide), h20, he.init_eq _ _ _ (.inl rfl), E.ptr]
    · rw [hdr_load he hwf hmf hSf 8 (by decide), h28]; rfl
    · rw [hdr_load he hwf hmf hSf 16 (by decide), h216]; rfl
  · refine ResultImage.of_loads ?_ ?_ ?_ (E.result_same he hmf (by rw [hSf]; decide) (by decide) hpad)
    · rw [res_load he hwf hmf hSf 0 8 (by decide), h10]
    · rw [res_load he hwf hmf hSf 8 8 (by decide), h18, he.init_eq _ _ _ (.inl rfl), E.len]
    · rw [res_load he hwf hmf hSf 16 2 (by decide), h116, eval_bytes2_0]
  · refine A.heap_frame' _ mk mf hheap (fun a ha => hfr a fun hw => ?_) hp
    rcases hpriv a ha with h | h
    · exact E.ownNotPriv (own a hw) h
    · exact E.oldNotOwn hc0 h (own a hw)
  · intro i hi
    rw [hfr _ fun hw => E.scratchNotOwn (by simpa [wordBytes] using hi) (own _ hw)]
    exact hscr i hi

/-- A `ret` leaf of OutOfMemory: error code 2, the list and the heap unchanged. -/
theorem oom_post (E : Entry eb A L items m) {env : Env} {S Sf : SState} {mk mf : Machine} {e : Nat}
    (he : EnvOk m env) (hS : Regs4 S) (hSf : Regs4 Sf) (hwf : Env.WF env Sf) (hmf : Match env Sf mf)
    (hregs : (calleeSaved.filter (· ≠ 2)).all (fun i => Sf.reg i.val == .var i.val) = true)
    (hsp2 : Sf.reg 2 = .ptr 0 96)
    (hex : mf.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env)
    (hnw : Sf.mem.all (fun w => w.r != 2) = true)
    (hlow : Sf.mem.all (fun w => !(w.r == 1 && decide (w.off < 16) && decide (0 < w.off + w.n))) = true)
    (h116 : readConst Sf 1 16 2 = .bytes (.lit 2) 0 2) (hpad : PadKept Sf)
    (hinv : Inv eb A L m mk) (hfr : SameOutside (InWritable env S) mk mf) (hp : Preserved mk mf)
    (hn0 : 0 < (listLen m).toNat) (hheap : A.Heap L mk) (hscr : ScratchSame m mk) :
    PostG img eb A L items (BitVec.ofNat 64 e) m mf := by
  obtain ⟨hret, hinvf⟩ := ret_leaf E he hS hmf hregs hsp2 hex hinv hfr hp
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  have hn' : ¬ (listLen m).toNat = 0 := by omega
  refine ⟨hret, hinvf.1, ?_⟩
  show if (listLen m).toNat = 0 then _ else _
  rw [if_neg hn']
  refine .inr ⟨E.header_same he hmf (by rw [hSf]; decide) hnw,
    ⟨E.result_same he hmf (by rw [hSf]; decide) (by decide) hlow, ?_,
      E.result_same he hmf (by rw [hSf]; decide) (by decide) hpad⟩,
    A.heap_frame' L mk mf hheap (fun a ha => hfr a fun hw => E.ownNotPriv (own a hw) ha) hp,
    fun j hj => ?_⟩
  · show mf.load (m.reg 10 + BitVec.ofNat 64 16) 2 = _
    rw [res_load he hwf hmf hSf 16 2 (by decide), h116, eval_bytes2_2]
  · rw [hfr _ fun hw => E.scratchNotOwn hj (own _ hw)]; exact hscr j hj

/-- A `ret` leaf of length 0: the list becomes `arrayListEmpty e`, the result is `{p, 0}`. -/
theorem empty_post (E : Entry eb A L items m) {env : Env} {S Sf : SState} {mk mf : Machine} {e : Nat}
    (he : EnvOk m env) (hS : Regs4 S) (hSf : Regs4 Sf) (hwf : Env.WF env Sf) (hmf : Match env Sf mf)
    (hregs : (calleeSaved.filter (· ≠ 2)).all (fun i => Sf.reg i.val == .var i.val) = true)
    (hsp2 : Sf.reg 2 = .ptr 0 96)
    (hex : mf.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env)
    (h20 : readConst Sf 2 0 8 = .lit e) (h28 : readConst Sf 2 8 8 = .lit 0)
    (h216 : readConst Sf 2 16 8 = .lit 0) (h10 : readConst Sf 1 0 8 = .init 2 0 8)
    (h18 : readConst Sf 1 8 8 = .lit 0) (h116 : readConst Sf 1 16 2 = .bytes (.lit 0) 0 2)
    (hpad : PadKept Sf)
    (hinv : Inv eb A L m mk) (hfr : SameOutside (InWritable env S) mk mf) (hp : Preserved mk mf)
    (hn : (listLen m).toNat = 0)
    (hheap : A.Heap (if 0 < (listCap m).toNat then L.erase (listPtr m, (listCap m).toNat * eb) else L) mk)
    (hpriv : ∀ a, A.Priv (if 0 < (listCap m).toNat then L.erase (listPtr m, (listCap m).toNat * eb) else L) a →
        A.Priv L a ∨ (0 < (listCap m).toNat ∧ InRange (listPtr m) ((listCap m).toNat * eb) a))
    (hscr : ScratchSame m mk) :
    PostG img eb A L items (BitVec.ofNat 64 e) m mf := by
  obtain ⟨hret, hinvf⟩ := ret_leaf E he hS hmf hregs hsp2 hex hinv hfr hp
  have own : ∀ a, InWritable env S a → Own m a := fun a h => E.inWritable2 he hS h
  refine ⟨hret, hinvf.1, ?_⟩
  show if (listLen m).toNat = 0 then _ else _
  rw [if_pos hn]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · refine HeaderIs.of_loads ?_ ?_ ?_
    · rw [hdr_load he hwf hmf hSf 0 (by decide), h20]; rfl
    · rw [hdr_load he hwf hmf hSf 8 (by decide), h28]; rfl
    · rw [hdr_load he hwf hmf hSf 16 (by decide), h216]; rfl
  · refine ResultImage.of_loads ?_ ?_ ?_ (E.result_same he hmf (by rw [hSf]; decide) (by decide) hpad)
    · rw [res_load he hwf hmf hSf 0 8 (by decide), h10, he.init_eq _ _ _ (.inl rfl), E.ptr]
    · rw [res_load he hwf hmf hSf 8 8 (by decide), h18]; rfl
    · rw [res_load he hwf hmf hSf 16 2 (by decide), h116, eval_bytes2_0]
  · refine A.heap_frame' _ mk mf hheap (fun a ha => hfr a fun hw => ?_) hp
    rcases hpriv a ha with h | ⟨hc0, h⟩
    · exact E.ownNotPriv (own a hw) h
    · exact E.oldNotOwn hc0 h (own a hw)
  · rw [hfr _ fun hw => E.scratchNotOwn hj (own _ hw)]; exact hscr j hj

end

end ZesuExec.Fn.F5
