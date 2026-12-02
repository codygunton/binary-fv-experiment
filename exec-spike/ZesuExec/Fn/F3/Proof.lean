import ZesuExec.Fn.F3.Loop

/-!
# F3 proof, part 3: the leaves of `runW` after the call; `f3_spec_of`

Every leaf of `runW` (`Entry.lean`) after decodeItem's call reads decodeItem's outcome through
`CallFact` and returns, or enters the loop (`Loop.lean`). `f3_spec_of`: F3's contract over any
image `img` that contains `image` and in which decodeItem meets its contract (`F2.Contract img`,
which discharges the call in `CallHyp` and records the machine after it, `CallState`). The return
address of the call is not a cut point (programme plan S5 probe 2). `Final.lean` states it at
`zesuImage`.
-/

namespace ZesuExec.Fn.F3
open ZesuExec ZesuExec.Sym ZesuExec.Machine

set_option linter.unusedSimpArgs false

/-! ## From the return point -/

set_option hygiene false in
/-- A leaf's conditions as facts about the outcome words. -/
macro "f3_conds" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SBool.eval] at hcs
  try simp only [hst] at hcs
  try simp only [hfl] at hcs
  try simp only [hpl] at hcs
  simp only [Sym.eval] at hcs
  try simp [BitVec.ult, bne, BitVec.toNat_eq] at hcs))

/-- `Post`'s frame from a leaf's: the writable regions are the result, the slice and the frame;
decodeItem's frame is the rest of the 112 stack bytes. -/
theorem ret_soW {m mf : Machine} (e : Entry m)
    (hfr : SameOutside (FootW (envE m) S0 (X m)) m mf) :
    SameOutside (fun a => InRange (m.reg 10) 16 a ∨ InRange (m.reg 11) 16 a ∨
      InRange (m.reg 2 - 112) 112 a) m mf :=
  fun a ha => hfr a fun h => ha (h.elim (fun hw => e.writable (mh := m) hw) fun hx => .inr (.inr hx))

/-- A return leaf after the call. -/
theorem ret_leafW {img : Image} {m mh mf : Machine} (e : Entry m) {env' : Env} {lS : SState}
    {b : Nat}
    (he : RetEnv m mh env') (hv : ∀ i : Fin 32, env'.vars i.val = m.reg i) (hm' : Match env' lS mf)
    (hregs : (calleeSaved.filter (· ≠ 2)).all (fun i => lS.reg i.val == .var i.val) = true)
    (hsp : lS.reg 2 = .ptr 0 96)
    (hex : mf.pc = (Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env')
    (hfr : SameOutside (FootW (envE m) S0 (X m)) m mf)
    (hres : ∀ j < 16, mf.mem (m.reg 10 + BitVec.ofNat 64 j) =
      some (resultByte (inputOf m) ((m.mem (m.reg 10 + BitVec.ofNat 64 j)).getD 0) j))
    (hsl : ∀ j < 16, mf.mem (m.reg 11 + BitVec.ofNat 64 j) =
      some (sliceByte (wordAt m (m.reg 11)) (wordAt m (m.reg 11 + 8)) (inputOf m)
        ((m.mem (m.reg 11 + BitVec.ofNat 64 j)).getD 0) j)) :
    Reaches img b (Post m) mf :=
  Reaches.done (post_of (returns_leaf hm' hv hregs
    (by rw [hsp]; simp [Sym.eval, he.b0, BitVec.sub_add_cancel]) hex) (ret_soW e hfr) hres hsl)

/-- The calls' facts give every leaf after the call its environment: the entry environment with
decodeItem's outcome as in the machine `mh` right after the call. -/
theorem envW {img : Image} {m : Machine} {l : LeafW} (hl : l ∈ runW_leaves) {env' : Env}
    (hf : ∀ c ∈ l.calls,
      CallFact img (X m) (fun _ _ m₂ => CallState m m₂) (envE m) 64 env' l.wr c) :
    ∃ mh, RetEnv m mh env' := by
  have hlw : ∀ l ∈ runW_leaves, l.wr = [(0, 8, 40)] ∧ 0 < l.calls.length := by decide
  obtain ⟨hw, hlen⟩ := hlw l hl
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hlen
  obtain ⟨-, -, -, -, hp, hcw, hF, -⟩ := callsW l hl c hc
  obtain ⟨env₁, m₁, m₂, hag1, -, -, hcs, rest, hwr, hag2⟩ := hf c hc
  rw [hw, hp, hcw] at hwr
  have hr0 : rest = [] := by simpa using hwr
  rw [hp] at hag1
  rw [hF, hcw, hr0] at hag2
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3⟩ := envE_facts m
  have hreg : env'.regions = (envE m).regions := hag2.regions.trans hag1.regions
  have hb : ∀ r, env'.base r = (envE m).base r := fun r => by simp [Env.base, hreg]
  have hs : ∀ r, env'.size r = (envE m).size r := fun r => by simp [Env.size, hreg]
  have hmem : ∀ r j, env'.byte0 r j = if Ranges.covers [(0, 8, 40)] r j then
      (m₂.mem ((envE m).base r + BitVec.ofNat 64 j)).getD 0 else (envE m).byte0 r j := by
    intro r j
    rw [Env.byte0, hag2.mem0 r j rfl]
    simp only [Env.havoc, hag1.base]
    split
    · rfl
    · rw [hag1.mem0 r j rfl]; rfl
  refine ⟨m₂, by rw [hb, hb0], by rw [hb, hb1], by rw [hb, hb2], by rw [hb, hb3],
    by rw [hs, hs0], by rw [hs, hs1], by rw [hs, hs2], by rw [hs, hs3], fun r j hr hj => ?_,
    fun k hk => ?_, hcs⟩
  · rw [hmem, if_neg (by rcases hr with rfl | rfl <;> simp [Ranges.covers]), hb]; rfl
  · rw [hmem, if_pos (by simp [Ranges.covers]; omega), hb0]

/-- The machine at the loop entry leaf keeps the call state. -/
theorem CallState.of_leafW {m mh mf : Machine} (e : Entry m) {env' : Env} {lS : SState}
    (he : RetEnv m mh env') (hag : Env.Agree (envE m) env' 64 [(0, 8, 40)])
    (hm' : Match env' lS mf) (hfr : SameOutside (FootW (envE m) S0 (X m)) m mf)
    (hk : lS.reg 2 = .ptr 0 0 ∧ lS.reg 8 = .ptr 0 96 ∧ lS.reg 9 = .ptr 2 0 ∧
      lS.reg 18 = .ptr 1 0 ∧ lS.reg 19 = .ptr 3 0 ∧ lS.reg 20 = .init 1 8 8 ∧
      ∀ i ∈ calleeVars, lS.reg i = .var i)
    (hmem : lS.mem = [⟨0, 48, 8, .var 20⟩, ⟨0, 56, 8, .var 19⟩, ⟨0, 64, 8, .var 18⟩,
      ⟨0, 72, 8, .var 9⟩, ⟨0, 80, 8, .var 8⟩, ⟨0, 88, 8, .var 1⟩])
    (hreg : lS.regions = regionsR) : CallState m mf := by
  have hv : ∀ i : Fin 32, env'.vars i.val = m.reg i := fun i =>
    (hag.vars i.val (by omega)).trans (entryEnv_var m _ i)
  have g : ∀ i : Fin 32, mf.reg i = (lS.reg i.val).eval env' := fun i => (hm'.regs i).symm
  obtain ⟨k2, k8, k9, k18, k19, k20, kv⟩ := hk
  have h96 := e.sp96
  have h112 := e.sp112
  obtain ⟨hlo, hhi, -⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have hm0 : ∀ j < 96, mf.mem (m.reg 2 - 96 + BitVec.ofNat 64 j) =
      some (memByte env' lS.mem 0 j) := fun j hj => by
    have := hm'.mem 0 j (by rw [hreg]; decide) (by rw [he.s0]; exact hj)
    rwa [he.b0] at this
  have hv1 : env'.vars 1 = m.reg 1 := hv 1
  have hv8 : env'.vars 8 = m.reg 8 := hv 8
  have hv9 : env'.vars 9 = m.reg 9 := hv 9
  have hv18 : env'.vars 18 = m.reg 18 := hv 18
  have hv19 : env'.vars 19 = m.reg 19 := hv 19
  have hv20 : env'.vars 20 = m.reg 20 := hv 20
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw t ht => ?_, ?_, fun k hk => ?_, ?_⟩
  · rw [g i, kv _ hi]; exact hv i
  · rw [g 2]; show (lS.reg 2).eval _ = _; rw [k2]; simp [Sym.eval, he.b0]
  · rw [g 8]; show (lS.reg 8).eval _ = _; rw [k8]; simp [Sym.eval, he.b0, BitVec.sub_add_cancel]
  · rw [g 9]; show (lS.reg 9).eval _ = _; rw [k9]; simp [Sym.eval, he.b2]
  · rw [g 18]; show (lS.reg 18).eval _ = _; rw [k18]; simp [Sym.eval, he.b1]
  · rw [g 19]; show (lS.reg 19).eval _ = _; rw [k19]; simp [Sym.eval, he.b3]
  · rw [g 20]; show (lS.reg 20).eval _ = _; rw [k20, Sym.eval_agree hag _ (by decide)]
    exact len_eval e
  · simp only [knownR, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at ht ⊢ <;>
      rw [hm0 _ (by omega), hmem] <;>
      simp [memByte_cons, Write.covers, savedOf, Sym.eval, hv1, hv8, hv9, hv18, hv19, hv20] <;>
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel_left] <;>
      intro h <;> omega
  · obtain ⟨before, hbl, hbb⟩ := he.call.2.2.2.2.2.2.2.2.1
    refine ⟨before, hbl, fun k hk => ?_⟩
    rw [hm0 _ (by omega)]
    have hnone : memByte env' lS.mem 0 (8 + k) = env'.byte0 0 (8 + k) := by
      rw [hmem]; unfold memByte
      rw [List.find?_eq_none.mpr (by
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Write.covers] <;> omega)]
    rw [hnone, he.out k hk, hbb k hk]; rfl
  · rw [hm0 _ hk]; rfl
  · have hfr' : SameOutside (FootW env' S0 (X m)) m mf := fun a ha => hfr a fun h =>
      ha (h.elim (fun hw => .inl (InWritable.of_regions (env' := envE m)
        (hag.regions.symm) rfl hw)) .inr)
    refine so_of_leafW hfr' (fun _ h => h) hm' (by rw [hreg]; rfl)
      (fun r j hr hj hn => ?_) (fun r j hr hj hn => ?_)
    · have hr0 : r ≠ 0 := by rintro rfl; rw [hmem] at hn; simp at hn
      have hcov : Ranges.covers [(0, 8, 40)] r j = false := by simp [Ranges.covers]; omega
      rw [Env.byte0, hag.mem0 r j hcov, hag.base]
      exact e.init r j hr (by rwa [← hag.size])
    · have hr0 : r = 0 := by
        simp only [S0, entryState, regionsR, List.length_cons, List.length_nil] at hr
        rw [hmem] at hn
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with h | h | h | h <;>
          subst h <;> simp at hn ⊢
      subst hr0
      rw [he.s0] at hj; rw [he.b0]
      unfold InRange; rw [toNat_add_ofNat (by rw [h96]; omega), h96, h112]; omega

/-- decodeItem's footprint lies in the 112 stack bytes below the entry `sp`, outside the frame
bytes `0 .. 7` and `48 .. 95`. -/
theorem callee_fp {m m1 : Machine} (e : Entry m) (r2 : m1.reg 2 = m.reg 2 - 96)
    (r10 : m1.reg 10 = m.reg 2 - 96 + BitVec.ofNat 64 8) {a : Word}
    (h : InRange (m1.reg 10) 40 a ∨ InRange (m1.reg 2 - 16) 16 a) :
    (m.reg 2).toNat - 112 ≤ a.toNat ∧ a.toNat < (m.reg 2).toNat - 48 ∧
      ¬ ((m.reg 2).toNat - 96 ≤ a.toNat ∧ a.toNat < (m.reg 2).toNat - 88) := by
  have h96 := e.sp96
  obtain ⟨hlo, hhi, -⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have hout : (m1.reg 10).toNat = (m.reg 2).toNat - 88 := by
    rw [r10, toNat_add_ofNat (by rw [h96]; omega), h96]; omega
  have hfr : (m1.reg 2 - 16).toNat = (m.reg 2).toNat - 112 := by
    rw [r2, BitVec.toNat_sub, h96]; simp; omega
  rcases h with h | h <;> simp only [InRange, hout, hfr] at h <;> omega

/-! ## The leaves of `runW` after the call -/

theorem leavesW {img : Image} [Image.RoRange img] (hsub : image.Sub img) {m : Machine}
    (e : Entry m) (hro : RodataLoaded img m) : ∀ l ∈ runW_leaves, ∀ env',
    Env.Agree (envE m) env' 64 l.wr → (∀ c ∈ l.leaf.conds, c.eval env' = true) →
    (∀ o ∈ l.leaf.obligs, o.holds env') ∧ l.leaf.S.steps - S0.steps ≤ bound ∧
    ((∀ c ∈ l.calls,
        CallFact img (X m) (fun _ _ m₂ => CallState m m₂) (envE m) 64 env' l.wr c) →
      ∀ m', Match env' l.leaf.S m' → ExitOk env' l.leaf.exit m' →
        SameOutside (FootW (envE m) S0 (X m)) m m' →
        Reaches img (bound - (l.leaf.S.steps - S0.steps)) (Post m) m') := by
  intro l hl env' hag hcs
  have hl0 := hl
  have hv : ∀ i : Fin 32, env'.vars i.val = m.reg i := fun i =>
    (hag.vars i.val (by omega)).trans (entryEnv_var m _ i)
  have hv1 : env'.vars 1 = m.reg 1 := hv 1
  have hal : ((Sym.bin .and (.var 1) (.lit 18446744073709551614)).eval env').toNat % 4 = 0 := by
    have := e.ra; unfold RetAligned at this
    simpa [Sym.eval, BinOp.eval, notOne, hv1] using this
  have hlen : (inputOf m).length = (wordAt m (m.reg 11 + 8)).toNat := by simp [bytesOf]
  have hfit := e.inputFit
  have hok1 : ∀ l ∈ runW_leaves, (Sym.init 1 8 8).okB 64 l.wr = true := by decide
  have hlenE : (Sym.init 1 8 8).eval env' = wordAt m (m.reg 11 + 8) := by
    rw [Sym.eval_agree hag _ (hok1 l hl)]
    exact len_eval e
  simp only [runW_leaves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · -- status error: decodeItem failed
    refine ⟨by simpa [Oblig.holds] using hal, by decide, fun hf m' hm' hex hfr => ?_⟩
    obtain ⟨mh, he⟩ := envW hl0 hf
    rcases hd : F2.decode (inputOf m) with _ | ⟨b, h, p⟩
    · have hn : nextUint64 (inputOf m) = none := by simp [nextUint64, hd]
      exact ret_leafW e he hv hm' (by decide) rfl hex hfr (res_err he hm' rfl (by decide) hn)
        (sl_kept he hm' rfl (by decide) hn)
    · have hst := (outcome_ok he hd).1
      first | leaf_infeasible | (exfalso; f3_conds)
  · -- a list item
    refine ⟨by simpa [Oblig.holds] using hal, by decide, fun hf m' hm' hex hfr => ?_⟩
    obtain ⟨mh, he⟩ := envW hl0 hf
    rcases hd : F2.decode (inputOf m) with _ | ⟨b, h, p⟩
    · have hst := outcome_err he hd
      first | leaf_infeasible | (exfalso; f3_conds)
    · obtain ⟨hst, hfl, -⟩ := outcome_ok he hd
      cases b
      · first | leaf_infeasible | (exfalso; f3_conds)
      · have hn : nextUint64 (inputOf m) = none := by simp [nextUint64, hd]
        exact ret_leafW e he hv hm' (by decide) rfl hex hfr (res_err he hm' rfl (by decide) hn)
          (sl_kept he hm' rfl (by decide) hn)
  · -- empty payload
    refine ⟨by simpa [Oblig.holds] using hal, by decide, fun hf m' hm' hex hfr => ?_⟩
    obtain ⟨mh, he⟩ := envW hl0 hf
    rcases hd : F2.decode (inputOf m) with _ | ⟨b, h, p⟩
    · have hst := outcome_err he hd
      first | leaf_infeasible | (exfalso; f3_conds)
    · obtain ⟨hst, hfl, hpl, hcons, -⟩ := outcome_ok he hd
      obtain ⟨-, -, -, hp64⟩ := decode_success hd
      have hcw : (Sym.init 0 32 8).eval env' = BitVec.ofNat 64 (h + p) := hcons
      cases b
      · f3_conds
        simp only [Nat.mod_eq_of_lt hp64] at hcs
        have hp0 : p = 0 := by omega
        subst hp0
        have hs := nextUint64_ok hd (by decide)
        refine ret_leafW e he hv hm' (by decide) rfl hex hfr
          (res_ok he hm' rfl (a := .lit 0) (by decide) (by simp [Sym.eval, F2.bigEndian]) hs)
          (sl_ok he hm' rfl (p := .bin .add (.ptr 3 0) (.init 0 32 8))
            (q := .bin .sub (.init 1 8 8) (.init 0 32 8)) (by decide) ?_ ?_ hs)
        · show (Sym.ptr 3 0).eval _ + (Sym.init 0 32 8).eval _ = _
          rw [hcw]; simp [Sym.eval, he.b3]
        · show (Sym.init 1 8 8).eval _ - (Sym.init 0 32 8).eval _ = _
          rw [hcw, hlenE]
      · first | leaf_infeasible | (exfalso; f3_conds)
  · -- loop entry
    refine ⟨by simp, by decide, fun hf m' hm' hex hfr => ?_⟩
    obtain ⟨mh, he⟩ := envW hl0 hf
    rcases hd : F2.decode (inputOf m) with _ | ⟨b, h, p⟩
    · have hst := outcome_err he hd
      first | leaf_infeasible | (exfalso; f3_conds)
    · obtain ⟨hst, hfl, hpl, hcons, hptr⟩ := outcome_ok he hd
      obtain ⟨hh9, hhp, h128, hp64⟩ := decode_success hd
      rw [hlen] at hhp
      have hcw : (Sym.init 0 32 8).eval env' = BitVec.ofNat 64 (h + p) := hcons
      cases b
      · f3_conds
        simp only [Nat.mod_eq_of_lt hp64] at hcs
        have hp8 : p ≤ 8 := by omega
        have hp0 : p ≠ 0 := by omega
        have hhead : ¬ (inputOf m).head? = some 128 := fun h' => hp0 (h128 h')
        have hI : Inv m h p 0 m' := by
          refine ⟨CallState.of_leafW e he hag hm' hfr (by decide) rfl rfl, hex, hd, by omega, hp8,
            by omega, by rw [Nat.mod_eq_of_lt (by omega)] at hhp; exact hhp, ?_, ?_, ?_, ?_⟩
          · rw [← hm'.regs 10]; exact hcw
          · rw [← hm'.regs 11]; show (Sym.lit 0).eval _ = _; simp [Sym.eval, F2.bigEndian]
          · rw [← hm'.regs 12]
            show (Sym.init 0 8 8).eval env' = _
            rw [hptr, if_neg hhead]; rfl
          · rw [← hm'.regs 13]
            show (Sym.init 0 8 8).eval env' + (Sym.init 0 16 8).eval env' = _
            rw [hptr, if_neg hhead, hpl, ofNat_add_ofNat]
        exact (loop_reaches hsub e hro (p - 1) 0 m' (by omega) hI).mono
          (by show _ ≤ bound - (105 - 0); unfold bound; omega) fun _ h => h
      · first | leaf_infeasible | (exfalso; f3_conds)
  · -- more than 8 payload bytes
    refine ⟨by simpa [Oblig.holds] using hal, by decide, fun hf m' hm' hex hfr => ?_⟩
    obtain ⟨mh, he⟩ := envW hl0 hf
    rcases hd : F2.decode (inputOf m) with _ | ⟨b, h, p⟩
    · have hst := outcome_err he hd
      first | leaf_infeasible | (exfalso; f3_conds)
    · obtain ⟨hst, hfl, hpl, -⟩ := outcome_ok he hd
      obtain ⟨-, -, -, hp64⟩ := decode_success hd
      cases b
      · f3_conds
        simp only [Nat.mod_eq_of_lt hp64] at hcs
        have hn : nextUint64 (inputOf m) = none := by
          have h8 : 8 < p := by omega
          simp [nextUint64, hd]; omega
        exact ret_leafW e he hv hm' (by decide) rfl hex hfr (res_err he hm' rfl (by decide) hn)
          (sl_kept he hm' rfl (by decide) hn)
      · first | leaf_infeasible | (exfalso; f3_conds)

/-! ## The end theorem -/

/-- F3's contract over any image `img` that contains `image` and in which decodeItem meets its
contract. -/
theorem f3_spec_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hF2 : F2.Contract img) : Contract img := by
  intro m hpc hpre
  have e := Entry.of_pre hpre
  have hro : RodataLoaded img m := hpre.1
  refine runWith_reaches_of_sub h (X := X m) (Qc := fun _ _ m₂ => CallState m m₂) runW ?_
    (e.wf m ov [⟨1, 0, 8, .ptr 3 0⟩]) e.match0 hpc hro (leavesW h e hro)
  -- the call: decodeItem by its contract `hF2`
  intro l hl c hc env₁ m₁ k hag1 _ _ hm1 hpc1 hrun hfr1
  obtain ⟨hok, ht, hr, -, hp, hcw, -, hb, hres, hokS, hov⟩ := callsW l hl c hc
  rw [hp] at hag1
  have hm1E : Match (envE m) c.S m₁ := Match.agree hag1.symm hokS hm1
  have hp1 := hrun.preserved
  obtain ⟨k₂, m₂, hk₂, hr₂, hpost, hp2⟩ :=
    Reaches.preserve (hF2 m₁ (by rw [hpc1, ht]) (pre_call e hro hm1E hok hp1))
  obtain ⟨hcs2, hpc2⟩ := call_state e hm1E hok hfr1 hp1 hpost hp2
  obtain ⟨-, r2, -, -, r10, -⟩ := call_regs e hm1E hok
  have h96 := e.sp96
  have h112 := e.sp112
  obtain ⟨hlo, hhi, -⟩ := e.ram
  unfold Layout.ramLo at hlo; unfold Layout.ramHi at hhi
  have hreg : c.S.regions = regionsR := hok.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hb0, hb1, hb2, hb3, hs0, hs1, hs2, hs3⟩ := envE_facts m
  refine ⟨k₂, m₂, (by rw [hb]; exact hk₂), hr₂, ⟨(by rw [hr]; exact hpc2),
    CallRec.keep_of_returns hov hpost.1, (fun v hv => by rw [hres] at hv; cases hv),
    (fun r j hrl hj hcov => ?_), (fun r j _ hj hcov => ?_), (fun a ha => ?_),
    (fun a b _ _ hab => e.ro_of hro hcs2.2.2.2.2.2.2.2.2.2.2 a b hab)⟩, hcs2⟩
  · -- bytes outside the outcome: decodeItem writes only its outcome and its own frame
    rw [hag1.base]
    show m₂.mem ((envE m).base r + BitVec.ofNat 64 j) = m₁.mem ((envE m).base r + BitVec.ofNat 64 j)
    refine hpost.2.1 _ fun h => ?_
    have fp := callee_fp e r2 r10 h
    rw [hreg] at hrl
    simp only [regionsR, List.length_cons, List.length_nil] at hrl
    rw [hag1.size] at hj
    change j < (envE m).size r at hj
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [hs0] at hj; rw [hb0, toNat_add_ofNat (by rw [h96]; omega), h96] at fp
      rw [hcw] at hcov; simp [Ranges.covers] at hcov
      omega
    · rw [hs1] at hj; rw [hb1] at fp
      have := e.notStack e.d6 e.slFit hj
      unfold InRange at this; rw [h112] at this; omega
    · rw [hs2] at hj; rw [hb2] at fp
      have := e.notStack e.d5 e.resFit hj
      unfold InRange at this; rw [h112] at this; omega
    · rw [hs3] at hj; rw [hb3] at fp
      have := e.notStack e.d3 e.inputFit hj
      unfold InRange at this; rw [h112] at this; omega
  · -- the outcome bytes are present after the call
    rw [hcw] at hcov; simp [Ranges.covers] at hcov
    obtain ⟨⟨rfl, h8⟩, h48⟩ := hcov
    rw [hag1.base]
    show (m₂.mem ((envE m).base 0 + BitVec.ofNat 64 j)).isSome = true
    rw [hb0]
    exact hcs2.2.2.2.2.2.2.2.2.2.1 j (by omega)
  · -- decodeItem's footprint is inside the 112 stack bytes
    refine hpost.2.1 a fun h => ha (.inr ?_)
    have fp := callee_fp e r2 r10 h
    unfold X InRange; rw [h112]; omega

/--
info: 'ZesuExec.Fn.F3.f3_spec_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms f3_spec_of

end ZesuExec.Fn.F3
