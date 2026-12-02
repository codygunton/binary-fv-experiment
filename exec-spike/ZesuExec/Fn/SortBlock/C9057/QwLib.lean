import ZesuExec.Fn.SortBlock.C9057.QwLeaves2
import ZesuExec.Fn.SortBlock.C9057.PwLeaves3

/-!
# `sort.block.block__anon_9057`: the cache branches' leaf library (programme plan S28)

* the comparator on two elements, each in the items or in the cache (`EAt`): `callE_pre`,
  `callE_post`; the frame (its slots, the cache) kept by the call (`frame_call`, `slotsCall`,
  `cacheCall`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
/-! ## Registers across a run and a call -/

section
variable {m mh m' m'' : Machine}

/-- Registers the run leaves alone. -/
theorem qRegsRun {ss : SState} (hm : Match (envF cfg m mh) ss m') :
    ∀ {l : List (Nat × Word)}, (l.all fun p => decide (p.1 < 32) && decide (ss.reg p.1 = .var p.1)) = true →
      RegsAre mh l → RegsAre m' l
  | [], _, _ => trivial
  | (r, v) :: l, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨?_, qRegsRun hm hk.2 h2⟩
    rw [ZesuExec.Fn.Rotate.reg_at hm r hk.1.1, hk.1.2, Sym.eval_var, envF_vars cfg m mh r hk.1.1]; exact h1

/-- Callee-saved registers across a call. -/
theorem qRegsSaved (hcs : ∀ i ∈ calleeSaved, m''.reg i = m'.reg i) :
    ∀ {l : List (Nat × Word)}, (l.all fun p => decide (p.1 ∈ [9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])) = true →
      RegsAre m' l → RegsAre m'' l
  | [], _, _ => trivial
  | (r, v) :: l, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨?_, qRegsSaved hcs hk.2 h2⟩
    rw [← h1]
    have := hk.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact hcs _ (by decide)

end

theorem wsub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) : w a - w b = w (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]; omega

theorem qPtr392 {m mh : Machine} : (Sym.ptr 0 392).eval (envF cfg m mh) = cbase m := by
  rw [Sym.eval_ptr]; simp [envF, entryEnv, Env.base, cbase]

theorem cpk_add {m : Machine} (k n : Nat) : cpk m k + w (24 * n) = cpk m (k + n) := by
  rw [cpk, cpk, add_w_add, Nat.mul_add]

theorem ip_add {m : Machine} (k n : Nat) : ip m k + w (24 * n) = ip m (k + n) := by
  rw [ip, ip, add_w_add, Nat.mul_add]

theorem iR0 {m mh : Machine} : iR 0 m mh = 0 := by
  unfold iR; simp [Machine.reg]

/-- `24·n` plus a base, the compiler's form (`w24_add`) with a register of known value. -/
theorem w24v {m mh : Machine} {b : Sym} {r n : Nat} {vb : Word} (hb : b.eval (envF cfg m mh) = vb)
    (hr : mh.reg (Fin.ofNat 32 r) = w n) (hr32 : r < 32) (hn : n < 2 ^ 58) :
    (Sym.bin .add b (.bin .sub (.bin .sll (.var r) (.lit 5)) (.bin .sll (.var r) (.lit 3)))).eval
      (envF cfg m mh) = vb + w (24 * n) :=
  w24_add hb (by rw [Sym.eval_var, envF_vars cfg m mh r hr32]; exact hr) hn


section
variable {m mh m'' : Machine}

/-- An address in the cache, from `low`. -/
theorem cpkN (h : Pre cfg m) {e j : Nat} (he : e < 512) (hj : j ≤ 24) :
    (cpk m e + w j).toNat = (low cfg m).toNat + (840 + 24 * e + j) := by
  rw [cpk, cbase, frame_low h, add_w_add, add_w_add, add_w_add,
    lowN h (by rw [cfg_stack]; omega)]
  omega

theorem cpk_ne {m : Machine} (h : Pre cfg m) {e e' : Nat} (he : e < 512) (he' : e' < 512) (hne : e ≠ e') :
    cpk m e ≠ cpk m e' := fun heq => by
  have a := cpkN h he (j := 0) (by omega)
  have b := cpkN h he' (j := 0) (by omega)
  rw [heq] at a; omega

/-- Element `e` of `G` at `p`: in the items or in the cache. -/
def EAt (m mh : Machine) (p : Word) (G : Nat → Nat → Byte) (e : Nat) : Prop :=
  (SliceIs cfg.E (len m) (ptr m) mh G ∧ e < len m ∧ p = ip m e) ∨
    (SliceIs cfg.E 512 (cbase m) mh G ∧ e < 512 ∧ p = cpk m e)

theorem EAt.key {p : Word} {G : Nat → Nat → Byte} {e : Nat} (h : EAt m mh p G e) :
    AeLessThan.keyAt mh p = cfg.key (row cfg.E G e) := by
  rcases h with ⟨hs, he, rfl⟩ | ⟨hs, he, rfl⟩
  · exact key_at hs he
  · exact key_at hs he

/-- Where the element's field lies: the items (off the stack) or the cache (`low + 840 + 24e`). -/
theorem EAt.range (h : Pre cfg m) {p : Word} {G : Nat → Nat → Byte} {e : Nat} (he : EAt m mh p G e) :
    ∀ j ≤ 24, (p + w j).toNat = p.toNat + j ∧
      ((p.toNat + 24 ≤ (ptr m).toNat + cfg.E * len m ∧ (ptr m).toNat ≤ p.toNat ∧
          p.toNat = (ptr m).toNat + 24 * e) ∨
        (p.toNat = (low cfg m).toNat + (840 + 24 * e) ∧ e < 512)) := by
  intro j hj
  rcases he with ⟨hs, he, rfl⟩ | ⟨hs, he, rfl⟩
  · have a := itemN h he (j := j) hj
    have b := itemN0 h he
    simp only [ip, cfgE] at *
    rw [add_w_add, a, b]
    exact ⟨by omega, .inl ⟨by omega, by omega, rfl⟩⟩
  · have a := cpkN h he hj
    have b := cpkN h he (j := 0) (by omega)
    simp only [Nat.add_zero] at b
    rw [show cpk m e + w 0 = cpk m e from BitVec.add_zero _] at b
    rw [a, b]; exact ⟨by omega, .inr ⟨rfl, he⟩⟩

theorem EAt.field (h : Pre cfg m) {p : Word} {G : Nat → Nat → Byte} {e : Nat} (he : EAt m mh p G e) :
    AeLessThan.FieldOk mh p := by
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hram := pre_ram h
  have hr := he.range h AeLessThan.off (by decide)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [show (p + AeLessThan.w AeLessThan.off) = p + w 4 from rfl]
    simp only [Machine.readable, Machine.inRange, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    right
    rw [cfg_stack] at hl hlo
    simp only [AeLessThan.off, AeLessThan.klen, cfgE, Layout.ramLo, Layout.ramHi] at *
    rcases hr with ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> omega
  · rw [add_w_add]
    rcases he with ⟨hs, he, rfl⟩ | ⟨hs, he, rfl⟩
    · rw [ip, add_w_add]
      exact slice_some hs (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)
    · rw [cpk, add_w_add]
      exact slice_some hs (by simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *; omega)

/-- The comparator's `Pre` at a call on two distinct elements, each in the items or the cache. -/
theorem callE_pre (h : Pre cfg m) (hc : Common cfg m mh) {G1 G0 : Nat → Nat → Byte} {e1 e0 : Nat}
    (h1 : EAt m mh (mh.reg 10) G1 e1) (h0 : EAt m mh (mh.reg 11) G0 e0)
    (hne : mh.reg 10 ≠ mh.reg 11) (hra : RetAligned mh) : AeLessThan.PreAt imageC mh ∧ Ctx := by
  refine ⟨?_, h.ctx⟩
  have hfr := lt_frame h hc
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hsp : mh.reg 2 = low cfg m + w 448 := hc.2.1.trans (frame_low h)
  have hsN := lowN h (j := 448) (by decide)
  have hfN := lowN h (j := 240) (by decide)
  have hd := items_stack h
  have r1 := h1.range h AeLessThan.off (by decide)
  have r0 := h0.range h AeLessThan.off (by decide)
  have hne' : (mh.reg 10).toNat ≠ (mh.reg 11).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  rw [cfg_stack] at hl hlo hd
  have e2 : (mh.reg 2).toNat = (low cfg m).toNat + 448 := by rw [hsp, hsN]
  refine ⟨hc.1, ⟨?_, ?_, ?_, fun j hj => ?_⟩, hra, h1.field h, h0.field h, ?_, ?_, ?_⟩
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · simp only [Layout.ramLo, Layout.ramHi, AeLessThan.fs] at hlo hhi ⊢; omega
  · show (mh.mem (AeLessThan.frame mh + w j)).isSome = true
    rw [hfr, add_w_add]
    exact hc.2.2.2.2.1 _ (by simp only [AeLessThan.fs] at hj; simp only [cfg_stack]; omega)
  · unfold Disjoint; dsimp only; rw [r1.1, r0.1]
    simp only [AeLessThan.off, AeLessThan.klen, cfgE] at *
    rcases r1 with ⟨-, ⟨a1, b1, c1⟩ | c1⟩ <;> rcases r0 with ⟨-, ⟨a0, b0, c0⟩ | c0⟩ <;> omega
  · unfold Disjoint; dsimp only; rw [r1.1, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    rcases r1 with ⟨-, ⟨a1, b1, c1⟩ | c1⟩ <;> omega
  · unfold Disjoint; dsimp only; rw [r0.1, hfr, hfN]
    simp only [AeLessThan.off, AeLessThan.klen, AeLessThan.fs, cfgE] at *
    rcases r0 with ⟨-, ⟨a0, b0, c0⟩ | c0⟩ <;> omega

/-- The frame's bytes, kept by a comparator call (its frame lies below ours). -/
theorem frame_call (h : Pre cfg m) (hc : Common cfg m mh)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  intro j hj
  have hso := hp.1.2.1
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  refine hso _ fun hr => ?_
  have hj' : j < 13104 := by rw [cfg_fs] at hj; exact hj
  rw [hfr] at hr; unfold InRange at hr
  rw [hfN, frame_low h, add_w_add, lowN h (j := 448 + j) (by rw [cfg_stack]; omega)] at hr
  simp only [AeLessThan.fs] at hr; omega

theorem slots_frame {L : List (Nat × Word)}
    (hk : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hL : (L.all fun p => decide (p.1 + 8 ≤ 13104)) = true) (hs : SlotsAre mh (frame cfg m) L) :
    SlotsAre m'' (frame cfg m) L := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨o, v⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    exact ⟨hs.1.keep fun t ht => hk _ (by rw [cfg_fs]; omega), ih hL.2 hs.2⟩

theorem cache_frame {Ch : Nat → Nat → Byte}
    (hk : ∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j))
    (hC : CacheIs m mh Ch) : CacheIs m m'' Ch :=
  hC.keep fun e he o ho => by
    rw [cbase, add_w_add]; exact hk _ (by simp only [cfg_fs, cfgE] at *; omega)

/-- After the comparator call on two elements: `Common`, the result, the return address, the
callee-saved registers, every frame byte and the items kept. -/
theorem callE_post (h : Pre cfg m) (hc : Common cfg m mh) {G1 G0 : Nat → Nat → Byte} {e1 e0 : Nat}
    (h1 : EAt m mh (mh.reg 10) G1 e1) (h0 : EAt m mh (mh.reg 11) G0 e0)
    (hp : AeLessThan.Post mh m'' ∧ Fn.Preserved mh m'') :
    Common cfg m m'' ∧ m''.reg 10 = AeLessThan.res (ltBy cfg.key (row cfg.E G1 e1) (row cfg.E G0 e0)) ∧
      m''.pc = (mh.reg 1 &&& ~~~(1 : Word)) ∧ (∀ i ∈ calleeSaved, m''.reg i = mh.reg i) ∧
      (∀ j < cfg.fs, m''.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j)) ∧
      ∀ e < len m, ∀ o < cfg.E, m''.mem (ptr m + w (cfg.E * e + o)) = mh.mem (ptr m + w (cfg.E * e + o)) := by
  obtain ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩ := hp
  have hfr := lt_frame h hc
  have hfN := lowN h (j := 240) (by decide)
  have hR : ∀ a, InRange (AeLessThan.frame mh) AeLessThan.fs a →
      InRange (low cfg m) (cfg.stack - cfg.fs) a := fun a ha => by
    rw [hfr] at ha; unfold InRange at *; rw [hfN] at ha
    simp only [AeLessThan.fs, cfg_stack, cfg_fs] at *; omega
  have hmono : ∀ a, InRange (low cfg m) (cfg.stack - cfg.fs) a → InRange (low cfg m) cfg.stack a :=
    fun a ha => by unfold InRange at *; omega
  refine ⟨common_call h hc hR hso hpr (hcs 2 (by decide)) (hcs 8 (by decide)), ?_, hpc, hcs,
    frame_call h hc ⟨⟨⟨hpc, hcs⟩, hso, h10⟩, hpr⟩, fun e he o ho => hso _ fun ha =>
      items_not_stack h (in_items h he ho) (hmono _ (hR _ ha))⟩
  rw [h10, h1.key, h0.key]; rfl

end

end ZesuExec.Fn.SortBlock.C9057
