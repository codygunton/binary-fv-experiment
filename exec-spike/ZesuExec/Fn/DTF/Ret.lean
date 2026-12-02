import ZesuExec.Fn.DTF.Lemmas
import ZesuExec.Platform

/-!
# DTF: cut lemmas of the call return sites (programme plan S7 step 4)

`cut_ret`: the cut lemma of a return site whose callee writes only DTF's stack below the save
area, the outcome or result slots it is handed, the scratch word, the allocator's memory, or one
of DTF's blocks (`decodeItem`, `alloc`, `remap`, TX, `memcpy` into a block, F1 and F4 on a list
buffer that is a block, `IdxOk`). `ret_common` is "`Common` survives the call" per callee kind
(TX's `common_ret`/`common_f2` are the model); `RetFine` (checked by `decide` per cut) says the
cut's pointer-valued registers are callee-saved and held the same value at the call, and its
pointer-valued frame slots held the same value at the call and lie outside what the callee writes
(`Kind.Keeps`). After TX the live list gains the returned or leaked blocks; `added_priv` shows
they were `Priv g.L` (in the arena, apart from the caller's blocks). F1 and F4 may free the list
buffer and add its successor (`live_drop`, `live_swap`).

Not covered: `free` (the freed block must be one of DTF's, `OPEN/DTF/CUTS.md` group 3).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

/-! ## Separation from the entry's `Pre` -/

theorem owned_not_priv {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {a : Word} (h : Owned σ a) :
    ¬ σ.A.Priv σ.g.L a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hP⟩ := hpre
  rcases h with h | h | h
  · exact hP a (.inl h)
  · exact hP a (.inr (.inr (.inr (.inl h))))
  · exact hP a (.inr (.inr (.inr (.inr h))))

/-- `Priv` of DTF's live list lies in `Priv g.L` (`arena_split`). -/
theorem priv_sub {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hpre : PreAt img σ.A σ.g σ.m)
    (hlive : Live σ m L X) {a : Word} (h : σ.A.Priv L a) : σ.A.Priv σ.g.L a := by
  have hheap0 : σ.A.Heap σ.g.L σ.m := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena := (σ.A.arena_split L m a hlive.1).mpr (.inl h)
  rcases (σ.A.arena_split σ.g.L σ.m a hheap0).mp harena with h' | ⟨b, hb, hin⟩
  · exact h'
  · exact absurd ⟨b, hlive.2.1.symm.subset (List.mem_append_left _ hb), hin⟩
      (σ.A.priv_not_live L a h)

/-! ## What a callee may change -/

/-- Memory a callee may change: DTF's own or the allocator's, never the save area. -/
def CallR (σ : Sig) (a : Word) : Prop :=
  (Owned σ a ∨ σ.A.Priv σ.g.L a) ∧ ¬ InRange (σ.S - w 104) 104 a

/-- A range of DTF's stack below the save area. -/
theorem stack_R {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {lo : Word} {n : Nat} {a : Word}
    (hlo : σ.S.toNat - stackBytes ≤ lo.toNat) (hhi : lo.toNat + n + 104 ≤ σ.S.toNat)
    (h : InRange lo n a) : CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
  have h1 := S_sub_toNat hpre (k := 104) (by decide)
  have h2 := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
  have hs : InRange (σ.S - w stackBytes) stackBytes a := by
    simp only [InRange, h2] at h ⊢; omega
  refine ⟨⟨.inl (.inr (.inl hs)), fun hs' => ?_⟩, owned_not_priv hpre (.inr (.inl hs))⟩
  simp only [InRange, h1] at h hs'; omega

theorem priv_R {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {a : Word} (h : σ.A.Priv σ.g.L a) :
    CallR σ a := by
  refine ⟨.inr h, fun hs => owned_not_priv hpre (.inr (.inl ?_)) h⟩
  have h1 := S_sub_toNat hpre (k := 104) (by decide)
  have h2 := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
  have := pre_sp hpre
  simp only [InRange, h1, h2] at hs ⊢
  unfold stackBytes TX.stackBytes at *; omega

/-- `Live` survives a call that leaves `Priv L` alone. -/
theorem live_keep {σ : Sig} {mc m : Machine} {L X : List (Word × Nat)} (hlive : Live σ mc L X)
    {R : Word → Prop} (hso : SameOutside R mc m) (hp : Preserved mc m)
    (hR : ∀ a, R a → ¬ σ.A.Priv L a) : Live σ m L X :=
  ⟨σ.A.heap_frame' L mc m hlive.1 (fun a h => hso a fun hr => hR a hr h) hp, hlive.2.1,
    hlive.2.2⟩

/-- The blocks `Xo` keep their bytes from `mc` to `m`. -/
def XoKept (Xo : List (Word × Nat)) (mc m : Machine) : Prop :=
  ∀ b ∈ Xo, ∀ a, InRange b.1 b.2 a → m.mem a = mc.mem a

/-- DTF's blocks are pairwise apart (`live_ok` of the live list). -/
theorem live_pairwise {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X) :
    X.Pairwise (fun b c => b.1.toNat + b.2 ≤ c.1.toNat ∨ c.1.toNat + c.2 ≤ b.1.toNat) := by
  have hpw := (hlive.2.1.pairwise_iff fun {x y} h => Or.symm h).mp (σ.A.live_ok L m hlive.1).1
  exact (List.pairwise_append.mp hpw).2.1

/-- A byte of a block of `Xo` is in no block of `Xl`. -/
theorem xo_xl_apart {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) {b c : Word × Nat} (hb : b ∈ Xo) (hc : c ∈ Xl) {a : Word}
    (ha : InRange b.1 b.2 a) : ¬ InRange c.1 c.2 a := by
  have := (List.pairwise_append.mp (live_pairwise hlive)).2.2 b hb c hc
  simp only [InRange] at *
  omega

/-- A block of `Xl` is not one of `Xo`. -/
theorem xl_not_xo {σ : Sig} {m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ m L (Xo ++ Xl)) {b : Word × Nat} (hb : b ∈ Xl) : b ∉ Xo := fun ho => by
  obtain ⟨hpos, hram, -⟩ := hlive.2.2 b (List.mem_append_right _ hb)
  have hin : InRange b.1 b.2 b.1 := by
    unfold RamRange Layout.ramHi at hram; simp only [InRange]; omega
  exact xo_xl_apart hlive ho hb hin hin

/-- A byte of one of DTF's blocks is not the allocator's private memory under the live list. -/
theorem blk_not_priv {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X)
    {b : Word × Nat} (hb : b ∈ X) {a : Word} (ha : InRange b.1 b.2 a) : ¬ σ.A.Priv L a :=
  fun hP => σ.A.priv_not_live L a hP ⟨b, hlive.2.1.symm.subset (List.mem_append_right _ hb), ha⟩

/-- A byte of one of DTF's blocks is in `Priv g.L`. -/
theorem blk_gpriv {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X)
    {b : Word × Nat} (hb : b ∈ X) {a : Word} (ha : InRange b.1 b.2 a) : σ.A.Priv σ.g.L a :=
  (hlive.2.2 b hb).2.2 a ha

/-- `Xo` keeps its bytes across a step whose writes `R` are the allocator's private memory, memory
outside `Priv g.L`, or bytes of blocks of `Xl`. -/
theorem xoKept_of {σ : Sig} {mc m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ mc L (Xo ++ Xl)) {R : Word → Prop} (hso : SameOutside R mc m)
    (hR : ∀ a, R a → σ.A.Priv L a ∨ ¬ σ.A.Priv σ.g.L a ∨ ∃ c ∈ Xl, InRange c.1 c.2 a) :
    XoKept Xo mc m := fun b hb a ha => hso a fun hr => by
  have hbX : b ∈ Xo ++ Xl := List.mem_append_left _ hb
  rcases hR a hr with h | h | ⟨c, hc, hca⟩
  · exact blk_not_priv hlive hbX ha h
  · exact h (blk_gpriv hlive hbX ha)
  · exact xo_xl_apart hlive hb hc ha hca

/-- `Live` after a callee that adds the blocks `B` to `Xl`. -/
theorem live_assoc {σ : Sig} {m : Machine} {L Xo Xl B : List (Word × Nat)}
    (h : Live σ m L (Xo ++ Xl ++ B)) : Live σ m L (Xo ++ (Xl ++ B)) := by
  rwa [← List.append_assoc]

/-- `Common` survives a step (a call or a leaf) whose writes `R` are `CallR`. -/
theorem common_keep {σ : Sig} {mc m : Machine} (hc : Common σ mc)
    (hp : Preserved mc m) {R : Word → Prop} (hso : SameOutside R mc m)
    (hR : ∀ a, R a → CallR σ a) : Common σ m := by
  obtain ⟨hpc, hpre, hro, hsv, hst, hres, hscr, hfr⟩ := hc
  have hsp := pre_sp hpre
  refine ⟨hpc, hpre, RodataLoaded.preserved hro hp fun _ _ hb => rodata_low σ.ro hb,
    fun k hk => ?_, Present.of_preserved hst hp, Present.of_preserved hres hp,
    Present.of_preserved hscr hp, fun a ha => (hso a fun hr => ha (hR a hr).1).trans (hfr a ha)⟩
  rw [load_congr fun t ht => hso _ fun h => (hR _ h).2 ?_]
  · exact hsv k hk
  · have h1 := S_sub_toNat hpre (k := 104) (by decide)
    have h2 := S_sub_toNat hpre (k := 8 * (k + 1)) (by unfold stackBytes TX.stackBytes; omega)
    simp only [InRange, h1]
    rw [toNat_add_ofNat (by rw [h2]; unfold Layout.ramHi at hsp; omega), h2]
    unfold stackBytes TX.stackBytes at hsp
    omega

/-- A frame word survives a call whose writes miss it. -/
theorem frame_keep {σ : Sig} {mc m : Machine} (hpre : PreAt img σ.A σ.g σ.m) {R : Word → Prop}
    (hso : SameOutside R mc m) {o : Nat} (ho : o + 8 ≤ frameBytes)
    (hR : ∀ a, R a → a.toNat < σ.fr.toNat + o ∨ σ.fr.toNat + o + 8 ≤ a.toNat) :
    m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8 := by
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  unfold Layout.ramHi frameBytes stackBytes TX.stackBytes at *
  have hlt : (σ.fr + w o).toNat = σ.fr.toNat + o := toNat_add_ofNat (by omega)
  refine load_congr fun t ht => hso _ fun hr => ?_
  have := toNat_add_ofNat (b := σ.fr + w o) (j := t) (by omega)
  rcases hR _ hr with h | h <;> omega

theorem fr_add_toNat {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {k : Nat} (hk : k ≤ frameBytes) :
    (σ.fr + w k).toNat = σ.fr.toNat + k := by
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  unfold Layout.ramHi frameBytes stackBytes TX.stackBytes at *
  exact toNat_add_ofNat (by omega)

/-- The 16 bytes a leaf callee may use below DTF's frame (`sp = fr` at every call). -/
theorem below_fr_toNat {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) :
    (σ.fr + w 0 - 16).toNat = σ.fr.toNat - 16 := by
  have h := S_sub_toNat hpre (k := frameBytes + 16) (by unfold stackBytes frameBytes; decide)
  have hfr := fr_toNat hpre
  rw [show σ.fr + w 0 - 16 = σ.S - w (frameBytes + 16) by
    simp only [Sig.fr, w, frameBytes]; bv_omega, h, hfr]
  omega

/-! ## Per callee kind -/

/-- The frame offset a register of the call site's shape holds (`fr k`), if any. -/
def regFr (s : Site) (i : Nat) : Option Nat :=
  match s.shape.regs.lookup i with
  | some (.fr k) => some k
  | _ => none

theorem regFr_spec {s : Site} {i k : Nat} (h : regFr s i = some k) :
    s.shape.regs.lookup i = some (.fr k) := by
  unfold regFr at h
  split at h
  · next heq => cases h; exact heq
  · cases h

/-- The kinds `ret_common` covers, with what it needs of the call site: `sp = fr`; for
`decodeItem` the outcome slot `a0 = fr + k` below the save area; for TX the result `a0 = fr + k`
and the `rest` slice `a2 = fr + k'` below the save area. -/
def Kind.SiteFine : Kind → Site → Bool
  | .f2, s => regFr s 2 == some 0 &&
      (match regFr s 10 with | some k => decide (k + 40 + 104 ≤ frameBytes) | none => false)
  | .tx, s => regFr s 2 == some 0 &&
      (match regFr s 10, regFr s 12 with
       | some k, some k' => decide (k + 24 + 104 ≤ frameBytes ∧ k' + 16 + 104 ≤ frameBytes)
       | _, _ => false)
  | .f1, s => regFr s 2 == some 0 &&
      (match regFr s 10 with | some k => decide (k + 24 + 104 ≤ frameBytes) | none => false)
  | .f4, s => regFr s 2 == some 0 &&
      (match regFr s 10, regFr s 11 with
       | some k, some k' => decide (k + 24 + 104 ≤ frameBytes ∧ k' + 24 + 104 ≤ frameBytes)
       | _, _ => false)
  | .alloc, s | .remap, s | .memcpy, s | .free, s => regFr s 2 == some 0

/-- The frame word at `o` survives the call. -/
def Kind.Keeps : Kind → Site → Nat → Bool
  | .f2, s, o => match regFr s 10 with
    | some k => decide (o + 8 ≤ k ∨ k + 40 ≤ o)
    | none => false
  | .tx, s, o => match regFr s 10, regFr s 12 with
    | some k, some k' => decide ((o + 8 ≤ k ∨ k + 24 ≤ o) ∧ (o + 8 ≤ k' ∨ k' + 16 ≤ o))
    | _, _ => false
  | .f1, s, o => match regFr s 10 with
    | some k => decide (o + 8 ≤ k ∨ k + 24 ≤ o)
    | none => false
  | .f4, s, o => match regFr s 10, regFr s 11 with
    | some k, some k' => decide ((o + 8 ≤ k ∨ k + 24 ≤ o) ∧ (o + 8 ≤ k' ∨ k' + 24 ≤ o))
    | _, _ => false
  | .alloc, _, _ | .remap, _, _ | .memcpy, _, _ | .free, _, _ => true

theorem sp_fr {σ : Sig} {s : Site} {x : Idx} {r : Nat} {mc : Machine} (hsite : SiteA s r σ x mc)
    (h : regFr s 2 = some 0) : mc.reg 2 = σ.fr + w 0 :=
  hsite.2.2.1.1 _ (lookup_mem (regFr_spec h)) _ rfl

/-- What `ret_common` gives at the return machine `m` of the call from `mc`. -/
def RetOut (σ : Sig) (k : Kind) (s : Site) (mc m : Machine) : Prop :=
  Returns mc m ∧ Common σ m ∧ ∀ o, o + 8 ≤ frameBytes → k.Keeps s o = true →
    m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8

/-- What `ret_heap` gives: for the call site's live list `L` with blocks `Xo ++ Xl` (`IdxOk`), a
live list after the call with the same `Xo`, whose bytes the callee left alone. -/
def RetHeap (σ : Sig) (k : Kind) (x : Idx) (mc m : Machine) : Prop :=
  ∀ L Xo Xl, Live σ mc L (Xo ++ Xl) → IdxX k x mc L Xl →
    ∃ L' Xl', Live σ m L' (Xo ++ Xl') ∧ XoKept Xo mc m

/-- `RetOut` and `RetHeap`, per callee kind. -/
def RetOutH (σ : Sig) (k : Kind) (s : Site) (x : Idx) (mc m : Machine) : Prop :=
  Returns mc m ∧ Common σ m ∧ (∀ o, o + 8 ≤ frameBytes → k.Keeps s o = true →
    m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8) ∧ RetHeap σ k x mc m

theorem ret_f2 {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : Kind.SiteFine .f2 s = true) (hsite : SiteA s r σ x mc) (hq : F2.Post mc m)
    (hp : Preserved mc m) : RetOutH σ .f2 s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  simp only [Kind.SiteFine, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨h2, h10⟩ := hk
  cases h10' : regFr s 10 with
  | none => simp [h10'] at h10
  | some ka =>
    simp only [h10', decide_eq_true_eq] at h10
    have r10 : mc.reg 10 = σ.fr + w ka := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10')) _ rfl
    have r2 := sp_fr hsite h2
    have e10 := fr_add_toNat hpre (k := ka) (by omega)
    have e2 := below_fr_toNat hpre
    obtain ⟨hret, hso, -⟩ := hq
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    have hR : ∀ a, (InRange (mc.reg 10) 40 a ∨ InRange (mc.reg 2 - 16) 16 a) →
        CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
      rintro a (h | h)
      · rw [r10] at h
        exact stack_R hpre (by rw [e10]; unfold stackBytes TX.stackBytes; omega)
          (by rw [e10]; omega) h
      · rw [r2] at h
        exact stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega)
          (by rw [e2]; omega) h
    refine ⟨hret, common_keep hc hp hso (fun a h => (hR a h).1), fun o ho hko => ?_,
      fun L Xo Xl hlive _ => ⟨L, Xl, live_keep hlive hso hp fun a h hl =>
        (hR a h).2 (priv_sub hpre hlive hl), xoKept_of hlive hso fun a h => .inr (.inl (hR a h).2)⟩⟩
    simp only [Kind.Keeps, h10', decide_eq_true_eq] at hko
    refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h
    · rw [r10] at h; simp only [InRange, e10] at h; omega
    · rw [r2] at h; simp only [InRange, e2] at h; omega

/-- A frame word is DTF's stack, which the allocator's memory misses. -/
theorem frame_not_priv {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {o : Nat} (ho : o + 8 ≤ frameBytes)
    {a : Word} (h : σ.A.Priv σ.g.L a) : a.toNat < σ.fr.toNat + o ∨ σ.fr.toNat + o + 8 ≤ a.toNat := by
  have hfr := fr_toNat hpre
  have h2 := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
  have hsp := pre_sp hpre
  refine Classical.byContradiction fun hn => owned_not_priv hpre (.inr (.inl ?_)) h
  simp only [InRange, h2]
  unfold frameBytes stackBytes TX.stackBytes at *
  omega

/-- A block a callee adds to DTF's live list lies in `Priv g.L`: it is in the allocator's arena
and apart from the caller's blocks (`arena_split` at the entry and after the call, `live_ok`). -/
theorem added_priv {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {m : Machine}
    {L X B L' : List (Word × Nat)} (hLX : L.Perm (σ.g.L ++ X)) (hL' : L'.Perm (L ++ B))
    (hheap : σ.A.Heap L' m) {b : Word × Nat} (hb : b ∈ B) {a : Word} (ha : InRange b.1 b.2 a) :
    σ.A.Priv σ.g.L a := by
  have hheap0 : σ.A.Heap σ.g.L σ.m := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbL' : b ∈ L' := hL'.symm.subset (List.mem_append_right _ hb)
  have harena := (σ.A.arena_split L' m a hheap).mpr (.inr ⟨b, hbL', ha⟩)
  rcases (σ.A.arena_split σ.g.L σ.m a hheap0).mp harena with h | ⟨c, hc, hca⟩
  · exact h
  · exfalso
    have hp : L'.Perm ((σ.g.L ++ X) ++ B) := hL'.trans (hLX.append_right B)
    have hpw := (hp.pairwise_iff fun {x y} h => Or.symm h).mp (σ.A.live_ok L' m hheap).1
    have := (List.pairwise_append.mp hpw).2.2 c (List.mem_append_left _ hc) b hb
    simp only [InRange] at hca ha
    omega

/-- `Live` after a callee that adds the blocks `B` to the live list. -/
theorem live_ext {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {mc m : Machine}
    {L X B L' : List (Word × Nat)} (hlive : Live σ mc L X)
    (hB : ∀ b ∈ B, 0 < b.2 ∧ RamRange b.1 b.2) (hL' : L'.Perm (L ++ B))
    (hheap : σ.A.Heap L' m) : Live σ m L' (X ++ B) := by
  refine ⟨hheap, ?_, fun b hb => ?_⟩
  · rw [← List.append_assoc]; exact hL'.trans (hlive.2.1.append_right B)
  · rcases List.mem_append.mp hb with hb | hb
    · exact hlive.2.2 b hb
    · exact ⟨(hB b hb).1, (hB b hb).2, fun a ha => added_priv hpre hlive.2.1 hL' hheap hb ha⟩

theorem ret_alloc {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .alloc) (hk : Kind.SiteFine .alloc s = true) (hsite : SiteA s r σ x mc)
    (hq : allocPost σ.A x.1 mc m) (hp : Preserved mc m) : RetOutH σ .alloc s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hapre := hsite.2.2.2.2.2.1.1
  rw [hkd] at hapre
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  have hP0 : ∀ a, σ.A.Priv x.1 a → σ.A.Priv σ.g.L a := fun a h => by
    have hL0 : x.1 = L0 := hix0
    rw [hL0] at h
    exact priv_sub hpre hlive0 h
  simp only [Kind.SiteFine, beq_iff_eq] at hk
  have r2 := sp_fr hsite hk
  have e2 := below_fr_toNat hpre
  obtain ⟨hret, hso, hnew⟩ := hq
  have hRs : ∀ a, InRange (mc.reg 2 - 16) 16 a → CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    intro a h
    rw [r2] at h
    have hsp := pre_sp hpre
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    exact stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega) h
  refine ⟨hret, common_keep hc hp hso (fun a h => ?_), fun o ho _ => ?_,
    fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h
    · exact priv_R hpre (hP0 a h)
    · exact (hRs a h).1
  · refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h
    · exact frame_not_priv hpre ho (hP0 a h)
    · have hsp := pre_sp hpre
      unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
      rw [r2] at h; simp only [InRange, e2] at h; omega
  · have hL : x.1 = L := hix
    rw [hL] at hso hnew
    have kept : XoKept Xo mc m :=
      xoKept_of hlive hso fun a h => h.elim .inl fun h => .inr (.inl (hRs a h).2)
    rcases hnew with ⟨-, hh⟩ | ⟨-, hh, hram, -, -, -⟩
    · exact ⟨L, Xl, ⟨hh, hlive.2.1, hlive.2.2⟩, kept⟩
    · refine ⟨_, Xl ++ [(m.reg 10, (mc.reg 11).toNat)], live_assoc (live_ext hpre hlive
        (fun b hb => ?_) (List.Perm.refl _) hh), kept⟩
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨hapre.2.1, hram⟩

theorem ret_remap {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : Kind.SiteFine .remap s = true) (hsite : SiteA s r σ x mc) (hq : F0.Post mc m)
    (hp : Preserved mc m) : RetOutH σ .remap s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  simp only [Kind.SiteFine, beq_iff_eq] at hk
  have r2 := sp_fr hsite hk
  have e2 := below_fr_toNat hpre
  obtain ⟨hret, -, hso⟩ := hq
  have hR : ∀ a, InRange (mc.reg 2 - 16) 16 a → CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    intro a h
    rw [r2] at h
    have hsp := pre_sp hpre
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    exact stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega) h
  refine ⟨hret, common_keep hc hp hso (fun a h => (hR a h).1),
    fun o ho _ => frame_keep hpre hso ho fun a h => ?_,
    fun L Xo Xl hlive _ => ⟨L, Xl, live_keep hlive hso hp fun a h hl =>
      (hR a h).2 (priv_sub hpre hlive hl), xoKept_of hlive hso fun a h => .inr (.inl (hR a h).2)⟩⟩
  have hsp := pre_sp hpre
  unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
  rw [r2] at h; simp only [InRange, e2] at h; omega

/-! ### TX -/

/-- The scratch word: DTF's, outside its stack, not the allocator's. -/
theorem scratch_R {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {a : Word} (h : InRange TX.scratch 8 a) :
    CallR σ a ∧ ¬ σ.A.Priv σ.g.L a ∧ ¬ InRange (σ.S - w stackBytes) stackBytes a := by
  have h1 := S_sub_toNat hpre (k := 104) (by decide)
  have h2 := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
  have hsp := pre_sp hpre
  have d : TX.Apart TX.scratch 8 (σ.S - w stackBytes) stackBytes := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d, -⟩ := hpre
    exact d
  unfold TX.Apart at d
  rw [h2] at d
  refine ⟨⟨.inl (.inr (.inr h)), fun hs => ?_⟩, owned_not_priv hpre (.inr (.inr h)), fun hs => ?_⟩
  · simp only [InRange, h1] at hs h; unfold stackBytes TX.stackBytes at *; omega
  · simp only [InRange, h2] at hs h; omega

theorem returned_ok {p : Word} {es : List TX.EntryValue} {is : List TX.EntryImage}
    (hne : es ≠ [] → RamRange p (TX.entrySize * es.length))
    (hz : ∀ x ∈ List.zip es is, x.1.keys ≠ [] →
      RamRange x.2.keysPtr (TX.keySize * x.1.keys.length)) :
    ∀ b ∈ TX.returnedBlocks p es is, 0 < b.2 ∧ RamRange b.1 b.2 := by
  intro b hb
  simp only [TX.returnedBlocks, List.mem_append, List.mem_filterMap] at hb
  rcases hb with hb | ⟨⟨e, i⟩, hmem, hb⟩
  · split at hb
    · simp at hb
    · next h =>
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨Nat.mul_pos (by decide) (List.length_pos_iff.mpr h), hne h⟩
  · split at hb
    · simp at hb
    · next h =>
      simp only [Option.some.injEq] at hb
      subst hb
      exact ⟨Nat.mul_pos (by decide) (List.length_pos_iff.mpr h), hz _ hmem h⟩

theorem ret_tx {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .tx) (hk : Kind.SiteFine .tx s = true) (hsite : SiteA s r σ x mc)
    (hq : TX.PostAt img σ.A x.2.2 mc m) (hp : Preserved mc m) : RetOutH σ .tx s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  obtain ⟨hgL, hL0⟩ : x.2.2.L = x.1 ∧ x.1 = L0 := hix0
  have hP0 : ∀ a, σ.A.Priv x.1 a → σ.A.Priv σ.g.L a := fun a h => by
    rw [hL0] at h
    exact priv_sub hpre hlive0 h
  simp only [Kind.SiteFine, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨h2, h1012⟩ := hk
  cases h10' : regFr s 10 with
  | none => simp [h10'] at h1012
  | some ka =>
  cases h12' : regFr s 12 with
  | none => simp [h10', h12'] at h1012
  | some kb =>
  simp only [h10', h12', decide_eq_true_eq] at h1012
  have r10 : mc.reg 10 = σ.fr + w ka := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10')) _ rfl
  have r12 : mc.reg 12 = σ.fr + w kb := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h12')) _ rfl
  have r2 := sp_fr hsite h2
  have e10 := fr_add_toNat hpre (k := ka) (by omega)
  have e12 := fr_add_toNat hpre (k := kb) (by omega)
  have e2 : (σ.fr + w 0 - BitVec.ofNat 64 TX.stackBytes).toNat = σ.S.toNat - stackBytes := by
    rw [show σ.fr + w 0 - BitVec.ofNat 64 TX.stackBytes = σ.S - w stackBytes by
      simp only [Sig.fr, w, frameBytes, stackBytes]; bv_omega]
    exact S_sub_toNat hpre (Nat.le_refl _)
  obtain ⟨hret, hso, -, cls, consumed, -, -, -, himg⟩ := hq
  rw [hgL] at hso
  unfold frameBytes at *
  have hRs : ∀ a, (InRange (mc.reg 10) 24 a ∨ InRange (mc.reg 12) 16 a ∨
      InRange (mc.reg 2 - BitVec.ofNat 64 TX.stackBytes) TX.stackBytes a) →
      CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    rintro a (h | h | h)
    · rw [r10] at h
      exact stack_R hpre (by rw [e10]; unfold stackBytes TX.stackBytes at *; omega)
        (by rw [e10]; unfold stackBytes TX.stackBytes Layout.ramLo at *; omega) h
    · rw [r12] at h
      exact stack_R hpre (by rw [e12]; unfold stackBytes TX.stackBytes at *; omega)
        (by rw [e12]; unfold stackBytes TX.stackBytes Layout.ramLo at *; omega) h
    · rw [r2] at h
      exact stack_R hpre (by rw [e2]; exact Nat.le_refl _)
        (by rw [e2]; unfold stackBytes TX.stackBytes at *; omega) h
  refine ⟨hret, common_keep hc hp hso (fun a h => ?_), fun o ho hko => ?_,
    fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h | h | h | h
    · exact (hRs a (.inl h)).1
    · exact (hRs a (.inr (.inl h))).1
    · exact (hRs a (.inr (.inr h))).1
    · exact (scratch_R hpre h).1
    · exact priv_R hpre (hP0 a h)
  · simp only [Kind.Keeps, h10', h12', decide_eq_true_eq] at hko
    refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h | h | h | h
    · rw [r10] at h; simp only [InRange, e10] at h; omega
    · rw [r12] at h; simp only [InRange, e12] at h; omega
    · rw [r2] at h; simp only [InRange, e2] at h; unfold stackBytes TX.stackBytes at *; omega
    · have hs := (scratch_R hpre h).2.2
      have h2s := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
      simp only [InRange, h2s] at hs
      unfold frameBytes stackBytes TX.stackBytes at *
      omega
    · exact frame_not_priv hpre ho (hP0 a h)
  · have hL : x.1 = L := hix.2
    rw [hL] at hso
    have kept : XoKept Xo mc m := xoKept_of hlive hso fun a h => by
      rcases h with h | h | h | h | h
      · exact .inr (.inl (hRs a (.inl h)).2)
      · exact .inr (.inl (hRs a (.inr (.inl h))).2)
      · exact .inr (.inl (hRs a (.inr (.inr h))).2)
      · exact .inr (.inl (scratch_R hpre h).2.1)
      · exact .inl h
    cases cls with
    | ok es =>
      obtain ⟨p, is, -, -, -, -, hne, -, hz, L', hperm, hheap⟩ := himg
      rw [hgL, hL] at hperm
      exact ⟨L', Xl ++ TX.returnedBlocks p es is, live_assoc (live_ext hpre hlive
        (returned_ok hne fun y hy => (hz y hy).2.1) hperm hheap), kept⟩
    | invalidInput =>
      obtain ⟨-, -, -, lk, hlk, L', hperm, hheap⟩ := himg
      rw [hgL, hL] at hperm
      exact ⟨L', Xl ++ lk, live_assoc (live_ext hpre hlive hlk hperm hheap), kept⟩
    | allocationFailure =>
      obtain ⟨-, -, -, lk, hlk, L', hperm, hheap⟩ := himg
      rw [hgL, hL] at hperm
      exact ⟨L', Xl ++ lk, live_assoc (live_ext hpre hlive hlk hperm hheap), kept⟩

/-! ### `memcpy` -/

/-- A byte of `[lo, lo + n)` is `lo + j` for some `j < n`. -/
theorem inRange_off {lo a : Word} {n : Nat} (h : InRange lo n a) :
    ∃ j < n, a = lo + BitVec.ofNat 64 j := by
  refine ⟨a.toNat - lo.toNat, by simp only [InRange] at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [InRange] at h
  rw [toNat_add_ofNat (by omega)]
  omega

/-- The destination of a `memcpy` of `MemDst`: bytes of a block of `Xl`. -/
theorem memDst_in {mc : Machine} {Xl : List (Word × Nat)} (hdst : MemDst mc Xl) {a : Word}
    (ha : InRange (mc.reg 10) (mc.reg 12).toNat a) : ∃ b ∈ Xl, InRange b.1 b.2 a := by
  rcases hdst with h0 | ⟨b, hb, hin⟩
  · simp only [InRange, h0] at ha; omega
  · obtain ⟨j, hj, rfl⟩ := inRange_off ha
    exact ⟨b, hb, hin j hj⟩

/-- `memcpy` writes its destination, bytes of one of the loop's blocks (`MemDst`), and the
scratch word. -/
theorem ret_memcpy {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .memcpy) (hsite : SiteA s r σ x mc) (hq : MemcpyPost mc m)
    (hp : Preserved mc m) : RetOutH σ .memcpy s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  have h2 := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  have hq' : ziskMemcpy mc = some m := hq
  let R : Word → Prop := fun a =>
    InRange (mc.reg 10) (mc.reg 12).toNat a ∨ InRange TX.scratch 8 a
  have hso : SameOutside R mc m := fun a ha =>
    memcpy_out hq' (fun h => ha (.inl h)) (fun h => ha (.inr h))
  have hdG : ∀ a, InRange (mc.reg 10) (mc.reg 12).toNat a → σ.A.Priv σ.g.L a := fun a ha => by
    obtain ⟨b, hb, hin⟩ := memDst_in hix0 ha
    exact blk_gpriv hlive0 (List.mem_append_right _ hb) hin
  have hRs : ∀ a, InRange TX.scratch 8 a → ¬ InRange (σ.S - w stackBytes) stackBytes a :=
    fun a h => (scratch_R hpre h).2.2
  refine ⟨⟨by rw [memcpy_eq hq'], fun i _ => memcpy_reg hq' i⟩,
    common_keep hc hp hso (fun a h => h.elim (fun h => priv_R hpre (hdG a h))
      (fun h => (scratch_R hpre h).1)),
    fun o ho _ => frame_keep hpre hso ho fun a h => ?_, fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h
    · exact frame_not_priv hpre ho (hdG a h)
    · refine Classical.byContradiction fun hn => hRs a h ?_
      simp only [InRange, h2]
      unfold frameBytes stackBytes TX.stackBytes at *
      omega
  · have hix' : MemDst mc Xl := hix
    refine ⟨L, Xl, live_keep hlive hso hp fun a h hP => h.elim (fun h => ?_)
      (fun h => (scratch_R hpre h).2.1 (priv_sub hpre hlive hP)),
      xoKept_of hlive hso fun a h => h.elim (fun h => .inr (.inr (memDst_in hix' h)))
        (fun h => .inr (.inl (scratch_R hpre h).2.1))⟩
    obtain ⟨b, hb, hin⟩ := memDst_in hix' h
    exact blk_not_priv hlive (List.mem_append_right _ hb) hin hP

/-! ### F1 and F4: the list buffer is one of DTF's blocks -/

/-- One of DTF's blocks is not one of the caller's: erasing it from the live list erases it from
DTF's blocks. -/
theorem live_erase {σ : Sig} {m : Machine} {L X : List (Word × Nat)} (hlive : Live σ m L X)
    {b : Word × Nat} (hb : b ∈ X) : (L.erase b).Perm (σ.g.L ++ X.erase b) := by
  obtain ⟨hpos, hram, hpriv⟩ := hlive.2.2 b hb
  have hnot : b ∉ σ.g.L := fun hin => by
    have hin' : InRange b.1 b.2 b.1 := by
      unfold RamRange Layout.ramHi at hram; simp only [InRange]; omega
    exact σ.A.priv_not_live σ.g.L b.1 (hpriv _ hin') ⟨b, hin, hin'⟩
  exact (hlive.2.1.erase b).trans (by rw [List.erase_append_right _ hnot])

/-- `Live` after a callee that frees DTF's block `b`. -/
theorem live_drop {σ : Sig} {mc m : Machine} {L X : List (Word × Nat)} (hlive : Live σ mc L X)
    {b : Word × Nat} (hb : b ∈ X) (hheap : σ.A.Heap (L.erase b) m) :
    Live σ m (L.erase b) (X.erase b) :=
  ⟨hheap, live_erase hlive hb, fun b' hb' => hlive.2.2 b' (List.mem_of_mem_erase hb')⟩

/-- `Live` after a callee that frees DTF's block `b` and adds the block `nb`. -/
theorem live_swap {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {mc m : Machine} {L X : List (Word × Nat)}
    (hlive : Live σ mc L X) {b nb : Word × Nat} (hb : b ∈ X) (hpos : 0 < nb.2)
    (hram : RamRange nb.1 nb.2) (hheap : σ.A.Heap (L.erase b ++ [nb]) m) :
    Live σ m (L.erase b ++ [nb]) (X.erase b ++ [nb]) := by
  have hp := live_erase hlive hb
  refine ⟨hheap, by rw [← List.append_assoc]; exact hp.append_right _, fun b' hb' => ?_⟩
  rcases List.mem_append.mp hb' with h | h
  · exact hlive.2.2 b' (List.mem_of_mem_erase h)
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨hpos, hram, fun a ha => added_priv hpre hp (List.Perm.refl _) hheap
      (List.mem_singleton_self _) ha⟩

/-- `live_drop` for a block of `Xl`. -/
theorem live_dropL {σ : Sig} {mc m : Machine} {L Xo Xl : List (Word × Nat)}
    (hlive : Live σ mc L (Xo ++ Xl)) {b : Word × Nat} (hb : b ∈ Xl)
    (hheap : σ.A.Heap (L.erase b) m) : Live σ m (L.erase b) (Xo ++ Xl.erase b) := by
  have := live_drop hlive (List.mem_append_right _ hb) hheap
  rwa [List.erase_append_right _ (xl_not_xo hlive hb)] at this

/-- `live_swap` for a block of `Xl`. -/
theorem live_swapL {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {mc m : Machine}
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ mc L (Xo ++ Xl)) {b nb : Word × Nat}
    (hb : b ∈ Xl) (hpos : 0 < nb.2) (hram : RamRange nb.1 nb.2)
    (hheap : σ.A.Heap (L.erase b ++ [nb]) m) :
    Live σ m (L.erase b ++ [nb]) (Xo ++ (Xl.erase b ++ [nb])) := by
  have := live_swap hpre hlive (List.mem_append_right _ hb) hpos hram hheap
  rwa [List.erase_append_right _ (xl_not_xo hlive hb), List.append_assoc] at this

/-- `free` takes back one of DTF's blocks (`IdxOk .free`): it writes that block, the
allocator's memory and its stack frame. -/
theorem ret_free {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .free) (hk : Kind.SiteFine .free s = true) (hsite : SiteA s r σ x mc)
    (hq : freePost σ.A x.1 mc m) (hp : Preserved mc m) : RetOutH σ .free s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  obtain ⟨hL0, hb0⟩ : x.1 = L0 ∧ (mc.reg 11, (mc.reg 12).toNat) ∈ Xl0 := hix0
  have hP0 : ∀ a, σ.A.Priv x.1 a → σ.A.Priv σ.g.L a := fun a h => by
    rw [hL0] at h
    exact priv_sub hpre hlive0 h
  simp only [Kind.SiteFine, beq_iff_eq] at hk
  have r2 := sp_fr hsite hk
  have e2 := below_fr_toNat hpre
  obtain ⟨hret, hso, hheap, -⟩ := hq
  have hRs : ∀ a, InRange (mc.reg 2 - 16) 16 a → CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    intro a h
    rw [r2] at h
    have hsp := pre_sp hpre
    unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
    exact stack_R hpre (by rw [e2]; unfold stackBytes TX.stackBytes; omega) (by rw [e2]; omega) h
  have hbP : ∀ a, InRange (mc.reg 11) (mc.reg 12).toNat a → σ.A.Priv σ.g.L a :=
    fun a ha => blk_gpriv hlive0 (List.mem_append_right _ hb0) ha
  refine ⟨hret, common_keep hc hp hso (fun a h => ?_), fun o ho _ => ?_,
    fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h | h
    · exact priv_R hpre (hP0 a h)
    · exact priv_R hpre (hbP a h)
    · exact (hRs a h).1
  · refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h | h
    · exact frame_not_priv hpre ho (hP0 a h)
    · exact frame_not_priv hpre ho (hbP a h)
    · have hsp := pre_sp hpre
      unfold frameBytes stackBytes TX.stackBytes Layout.ramLo at *
      rw [r2] at h; simp only [InRange, e2] at h; omega
  · obtain ⟨hL, hb⟩ : x.1 = L ∧ (mc.reg 11, (mc.reg 12).toNat) ∈ Xl := hix
    rw [hL] at hso hheap
    refine ⟨_, _, live_dropL hlive hb hheap, xoKept_of hlive hso fun a h => ?_⟩
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr ⟨_, hb, h⟩)
    · exact .inr (.inl (hRs a h).2)

/-- The stack a callee with an `n`-byte frame uses below DTF's frame (`sp = fr`). -/
theorem below_fr_toNat' {σ : Sig} (hpre : PreAt img σ.A σ.g σ.m) {n : Nat} (hn : n ≤ TX.stackBytes) :
    (σ.fr + w 0 - BitVec.ofNat 64 n).toNat = σ.fr.toNat - n := by
  have h := S_sub_toNat hpre (k := frameBytes + n) (by unfold stackBytes frameBytes; omega)
  have hfr := fr_toNat hpre
  rw [show σ.fr + w 0 - BitVec.ofNat 64 n = σ.S - w (frameBytes + n) by
    simp only [Sig.fr, w, frameBytes]; bv_omega, h, hfr]
  omega

theorem ret_f1 {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .f1) (hk : Kind.SiteFine .f1 s = true) (hsite : SiteA s r σ x mc)
    (hq : F1.PostKeepAt img σ.A x.1 x.2.1 mc m) (hp : Preserved mc m) : RetOutH σ .f1 s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  obtain ⟨n1, n2, n3, n4, n5⟩ : stackBytes = 1584 ∧ frameBytes = 880 ∧ TX.stackBytes = 704 ∧
    Layout.ramLo = plat% ramAddr ∧ Layout.ramHi = 0xc0000000 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  obtain ⟨hL0, hbuf0⟩ : x.1 = L0 ∧
      BufOwn Xl0 (F1.wordAt mc (mc.reg 10)) (F1.wordAt mc (mc.reg 10 + 16)) := hix0
  have hP0 : ∀ a, σ.A.Priv x.1 a → σ.A.Priv σ.g.L a := fun a h => by
    rw [hL0] at h
    exact priv_sub hpre hlive0 h
  simp only [Kind.SiteFine, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨h2, h10⟩ := hk
  cases h10' : regFr s 10 with
  | none => simp [h10'] at h10
  | some ka =>
  simp only [h10', decide_eq_true_eq] at h10
  have r10 : mc.reg 10 = σ.fr + w ka := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10')) _ rfl
  have r2 := sp_fr hsite h2
  have e10 := fr_add_toNat hpre (k := ka) (by omega)
  have e2 : (σ.fr + w 0 - 128).toNat = σ.fr.toNat - 128 := below_fr_toNat' hpre (n := 128) (by decide)
  obtain ⟨⟨hret, hso, hbr⟩, -⟩ := hq
  have hbP : ∀ a, (0 < (F1.wordAt mc (mc.reg 10 + 16)).toNat ∧
      InRange (F1.wordAt mc (mc.reg 10))
        ((F1.wordAt mc (mc.reg 10 + 16)).toNat * F1.elemBytes) a) → σ.A.Priv σ.g.L a :=
    fun a ⟨h0, h⟩ => blk_gpriv hlive0 (List.mem_append_right _ (hbuf0 h0)) h
  have hRs : ∀ a, (InRange (mc.reg 10) 24 a ∨ InRange (mc.reg 2 - 128) 128 a) →
      CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    rintro a (h | h)
    · rw [r10] at h
      exact stack_R hpre (by rw [e10]; omega) (by rw [e10]; omega) h
    · rw [r2] at h
      exact stack_R hpre (by rw [e2]; omega) (by rw [e2]; omega) h
  refine ⟨hret, common_keep hc hp hso (fun a h => ?_), fun o ho hko => ?_,
    fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h | h | h | h
    · exact (hRs a (.inl h)).1
    · exact (hRs a (.inr h)).1
    · exact (scratch_R hpre h).1
    · exact priv_R hpre (hP0 a h)
    · exact priv_R hpre (hbP a h)
  · simp only [Kind.Keeps, h10', decide_eq_true_eq] at hko
    refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h | h | h | h
    · rw [r10] at h; simp only [InRange, e10] at h; omega
    · rw [r2] at h; simp only [InRange, e2] at h; omega
    · have hs := (scratch_R hpre h).2.2
      have h2s := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
      simp only [InRange, h2s] at hs
      unfold frameBytes stackBytes TX.stackBytes at *
      omega
    · exact frame_not_priv hpre ho (hP0 a h)
    · exact frame_not_priv hpre ho (hbP a h)
  · obtain ⟨hL, hbuf⟩ : x.1 = L ∧
        BufOwn Xl (F1.wordAt mc (mc.reg 10)) (F1.wordAt mc (mc.reg 10 + 16)) := hix
    rw [hL] at hso hbr
    have kept : XoKept Xo mc m := xoKept_of hlive hso fun a h => by
      rcases h with h | h | h | h | h
      · exact .inr (.inl (hRs a (.inl h)).2)
      · exact .inr (.inl (hRs a (.inr h)).2)
      · exact .inr (.inl (scratch_R hpre h).2.1)
      · exact .inl h
      · exact .inr (.inr ⟨_, hbuf h.1, h.2⟩)
    split at hbr
    · obtain ⟨-, -, hheap, -⟩ := hbr
      exact ⟨L, Xl, ⟨hheap, hlive.2.1, hlive.2.2⟩, kept⟩
    · rcases hbr with ⟨-, p', -, -, hR', -, hheap', -⟩ | ⟨-, -, hheap, -⟩
      · have hpos : 0 < F1.grown (mc.reg 12).toNat * F1.elemBytes := by
          unfold F1.grown F1.elemBytes; omega
        split at hheap'
        · next h0 => exact ⟨_, _, live_swapL hpre hlive (hbuf h0) hpos hR' hheap', kept⟩
        · exact ⟨_, _, live_assoc (live_ext hpre hlive (B := [(p', _)])
            (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨hpos, hR'⟩)
            (List.Perm.refl _) hheap'), kept⟩
      · exact ⟨L, Xl, ⟨hheap, hlive.2.1, hlive.2.2⟩, kept⟩

theorem ret_f4 {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hkd : s.kind = .f4) (hk : Kind.SiteFine .f4 s = true) (hsite : SiteA s r σ x mc)
    (hq : ToOwned.PostAt img F4.elemBytes σ.A x.1 x.2.1 F4.emptyPtr mc m) (hp : Preserved mc m) : RetOutH σ .f4 s x mc m := by
  have hc := hsite.2.1
  have hpre := hc.2.1
  have hfr := fr_toNat hpre
  have hsp := pre_sp hpre
  obtain ⟨n1, n2, n3, n4, n5⟩ : stackBytes = 1584 ∧ frameBytes = 880 ∧ TX.stackBytes = 704 ∧
    Layout.ramLo = plat% ramAddr ∧ Layout.ramHi = 0xc0000000 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpre4 := hsite.2.2.2.2.2.1.1
  rw [hkd] at hpre4
  obtain ⟨L0, Xo0, Xl0, hlive0, hix0, -, -⟩ := hsite.2.2.2.2.2.1.2
  rw [hkd] at hix0
  obtain ⟨hL0, hbuf0⟩ : x.1 = L0 ∧ BufOwn Xl0 (ToOwned.listPtr mc) (ToOwned.listCap mc) := hix0
  have hP0 : ∀ a, σ.A.Priv x.1 a → σ.A.Priv σ.g.L a := fun a h => by
    rw [hL0] at h
    exact priv_sub hpre hlive0 h
  have hnc : (ToOwned.listLen mc).toNat ≤ (ToOwned.listCap mc).toNat := hpre4.2.2.2.2.2.2.2.2.2.1
  simp only [Kind.SiteFine, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨h2, h1011⟩ := hk
  cases h10' : regFr s 10 with
  | none => simp [h10'] at h1011
  | some ka =>
  cases h11' : regFr s 11 with
  | none => simp [h10', h11'] at h1011
  | some kb =>
  simp only [h10', h11', decide_eq_true_eq] at h1011
  have r10 : mc.reg 10 = σ.fr + w ka := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h10')) _ rfl
  have r11 : mc.reg 11 = σ.fr + w kb := hsite.2.2.1.1 _ (lookup_mem (regFr_spec h11')) _ rfl
  have r2 := sp_fr hsite h2
  have e10 := fr_add_toNat hpre (k := ka) (by omega)
  have e11 := fr_add_toNat hpre (k := kb) (by omega)
  have e2 : (σ.fr + w 0 - 112).toNat = σ.fr.toNat - 112 := below_fr_toNat' hpre (n := 112) (by decide)
  obtain ⟨hret, hso, hbr⟩ := hq
  have hbP : ∀ a, (0 < (ToOwned.listCap mc).toNat ∧
      InRange (ToOwned.listPtr mc) ((ToOwned.listCap mc).toNat * F4.elemBytes) a) →
      σ.A.Priv σ.g.L a :=
    fun a ⟨h0, h⟩ => blk_gpriv hlive0 (List.mem_append_right _ (hbuf0 h0)) h
  have hRs : ∀ a, (InRange (mc.reg 10) 24 a ∨ InRange (mc.reg 11) 24 a ∨
      InRange (mc.reg 2 - 112) 112 a) → CallR σ a ∧ ¬ σ.A.Priv σ.g.L a := by
    rintro a (h | h | h)
    · rw [r10] at h
      exact stack_R hpre (by rw [e10]; omega) (by rw [e10]; omega) h
    · rw [r11] at h
      exact stack_R hpre (by rw [e11]; omega) (by rw [e11]; omega) h
    · rw [r2] at h
      exact stack_R hpre (by rw [e2]; omega) (by rw [e2]; omega) h
  refine ⟨hret, common_keep hc hp hso (fun a h => ?_), fun o ho hko => ?_,
    fun L Xo Xl hlive hix => ?_⟩
  · rcases h with h | h | h | h | h | h
    · exact (hRs a (.inl h)).1
    · exact (hRs a (.inr (.inl h))).1
    · exact (hRs a (.inr (.inr h))).1
    · exact (scratch_R hpre h).1
    · exact priv_R hpre (hP0 a h)
    · exact priv_R hpre (hbP a h)
  · simp only [Kind.Keeps, h10', h11', decide_eq_true_eq] at hko
    refine frame_keep hpre hso ho fun a h => ?_
    rcases h with h | h | h | h | h | h
    · rw [r10] at h; simp only [InRange, e10] at h; omega
    · rw [r11] at h; simp only [InRange, e11] at h; omega
    · rw [r2] at h; simp only [InRange, e2] at h; omega
    · have hs := (scratch_R hpre h).2.2
      have h2s := S_sub_toNat hpre (k := stackBytes) (Nat.le_refl _)
      simp only [InRange, h2s] at hs
      unfold frameBytes stackBytes TX.stackBytes at *
      omega
    · exact frame_not_priv hpre ho (hP0 a h)
    · exact frame_not_priv hpre ho (hbP a h)
  · obtain ⟨hL, hbuf⟩ : x.1 = L ∧ BufOwn Xl (ToOwned.listPtr mc) (ToOwned.listCap mc) := hix
    rw [hL] at hso hbr
    have kept : XoKept Xo mc m := xoKept_of hlive hso fun a h => by
      rcases h with h | h | h | h | h | h
      · exact .inr (.inl (hRs a (.inl h)).2)
      · exact .inr (.inl (hRs a (.inr (.inl h))).2)
      · exact .inr (.inl (hRs a (.inr (.inr h))).2)
      · exact .inr (.inl (scratch_R hpre h).2.1)
      · exact .inl h
      · exact .inr (.inr ⟨_, hbuf h.1, h.2⟩)
    split at hbr
    · obtain ⟨-, -, hheap, -⟩ := hbr
      split at hheap
      · next h0 => exact ⟨_, _, live_dropL hlive (hbuf h0) hheap, kept⟩
      · exact ⟨L, Xl, ⟨hheap, hlive.2.1, hlive.2.2⟩, kept⟩
    · next hn0 =>
      rcases hbr with ⟨p', -, hR', -, -, -, hheap', -⟩ | ⟨-, -, hheap, -⟩
      · have hpos : 0 < (ToOwned.listLen mc).toNat * F4.elemBytes := by
          unfold F4.elemBytes; omega
        exact ⟨_, _, live_swapL hpre hlive (hbuf (by omega)) hpos hR' hheap', kept⟩
      · exact ⟨L, Xl, ⟨hheap, hlive.2.1, hlive.2.2⟩, kept⟩

theorem ret_outH {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) : RetOutH σ s.kind s x mc m := by
  obtain ⟨hq, hp⟩ := hpost
  revert hk hq
  cases hkd : s.kind <;> intro hk hq
  case f2 => exact ret_f2 hk hsite hq hp
  case alloc => exact ret_alloc hkd hk hsite hq hp
  case remap => exact ret_remap hk hsite hq hp
  case tx => exact ret_tx hkd hk hsite hq hp
  case memcpy => exact ret_memcpy hkd hsite hq hp
  case f1 => exact ret_f1 hkd hk hsite hq hp
  case f4 => exact ret_f4 hkd hk hsite hq hp
  case free => exact ret_free hkd hk hsite hq hp
  all_goals simp [Kind.SiteFine] at hk

/-- "`Common` survives the call" for the kinds of `Kind.SiteFine`, with the frame words of
`Kind.Keeps`. -/
theorem ret_common {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) : RetOut σ s.kind s mc m :=
  let h := ret_outH hk hsite hpost
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- DTF's blocks across the call: `Xo` unchanged and its bytes kept. -/
theorem ret_heap {s : Site} {σ : Sig} {x : Idx} {r : Nat} {mc m : Machine}
    (hk : s.kind.SiteFine s = true) (hsite : SiteA s r σ x mc)
    (hpost : (calleeOf s.kind).Post σ x mc m) : RetHeap σ s.kind x mc m :=
  (ret_outH hk hsite hpost).2.2.2

/-! ## The cut lemma of a return site -/

def Val.isWord : Val → Bool
  | .inp | .slot => false
  | _ => true

theorem Val.isWord_of {σ : Sig} {v : Val} {a : Word} (h : v.word σ = some a) :
    v.isWord = true := by
  cases v <;> simp_all [Val.word, Val.isWord]

/-- The return site's pointer-valued registers are callee-saved and held the same value at the
call; its pointer-valued frame slots held the same value at the call and survive the callee. -/
def RetFine (d : CutData) (s : Site) : Bool :=
  d.shape.regs.all (fun p => !p.2.isWord ||
    (decide (p ∈ s.shape.regs) && decide (Fin.ofNat 32 p.1 ∈ calleeSaved))) &&
  d.shape.slots.all (fun p => !p.2.isWord || (decide (p ∈ s.shape.slots) && s.kind.Keeps s p.1))

/-- The return-site checks of `cut_ret`, by `decide` per cut. -/
def RetCheck (d : CutData) : Bool :=
  match d.site with
  | some s => s.kind.SiteFine s && RetFine d s
  | none => false

/-- The cut lemma of a return site (not also a jump target) of a `Kind.SiteFine` callee. -/
theorem cut_ret (d : CutData) (hpc : d.pc ≠ entry) (hpl : d.plain = false)
    (hx : d.shape.extra = []) (hfine : d.shape.Fine = true) (hck : RetCheck d = true)
    (hra : (w d.pc &&& ~~~(1 : Word)).toNat = d.pc) : CutOK (vcPlan img) (mkCut d) := by
  intro σ m hA
  cases hs : d.site with
  | none => simp [RetCheck, hs] at hck
  | some s =>
  simp only [RetCheck, hs, Bool.and_eq_true] at hck
  obtain ⟨hk, hrf⟩ := hck
  simp only [mkCut, if_neg hpc, ACut, hs, hpl, Bool.false_eq_true, false_and, false_or,
    Option.some.injEq, exists_eq_left'] at hA
  obtain ⟨mc, x, hsite, hpost⟩ := hA
  obtain ⟨hret, hc, hkeep⟩ := ret_common hk hsite hpost
  have hfine' := hfine
  simp only [Shape.Fine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfine'
  simp only [RetFine, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hrf
  obtain ⟨hrr, hrs⟩ := hrf
  have hsh : ShapeOk σ d.shape m := by
    constructor
    · intro p hp v hv
      rcases hrr p hp with h | ⟨hmem, hcs⟩
      · rw [Val.isWord_of hv] at h; cases h
      · rw [hret.2 _ hcs]; exact hsite.2.2.1.1 p hmem v hv
    · intro p hp v hv
      rcases hrs p hp with h | ⟨hmem, hke⟩
      · rw [Val.isWord_of hv] at h; cases h
      · rw [hkeep p.1 (hfine'.2 p hp).1.2 hke]
        exact hsite.2.2.1.2 p hmem v hv
  have hpcm : m.pc.toNat = d.pc := by rw [hret.1, hsite.1, hra]
  have hwf : Env.WF (envOf d.shape σ m) d.shape.S := by
    have := pre_wf hc.2.1 m d.shape.ov d.shape.known
    rw [Shape.S, hx, List.append_nil]
    exact Env.WF.of_regions this (regionsOf_base hx σ m)
  exact ⟨hwf, match_plain hc.avail hsh hx hfine, hc.2.2.1, hpcm⟩

/-- The cut lemma of a return site also reached by a jump (`DTF+0x2560`): the plain branch as
`cut_plain`, the return branch as `cut_ret`. -/
theorem cut_both (d : CutData) (hpc : d.pc ≠ entry) (hx : d.shape.extra = [])
    (hfine : d.shape.Fine = true) (hck : RetCheck d = true)
    (hra : (w d.pc &&& ~~~(1 : Word)).toNat = d.pc) : CutOK (vcPlan img) (mkCut d) := by
  intro σ m hA
  have hA' := hA
  simp only [mkCut, if_neg hpc, ACut] at hA'
  rcases hA' with ⟨-, hpcm, hc, hsh, -⟩ | ⟨s, hs, hret⟩
  · have hwf : Env.WF (envOf d.shape σ m) d.shape.S := by
      have := pre_wf hc.2.1 m d.shape.ov d.shape.known
      rw [Shape.S, hx, List.append_nil]
      exact Env.WF.of_regions this (regionsOf_base hx σ m)
    exact ⟨hwf, match_plain hc.avail hsh hx hfine, hc.2.2.1, hpcm⟩
  · exact cut_ret { d with plain := false } hpc rfl hx hfine hck hra σ m
      (by simp only [mkCut, if_neg hpc, ACut]; exact .inr ⟨s, hs, hret⟩)

end ZesuExec.Fn.DTF
