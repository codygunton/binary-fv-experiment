import ZesuExec.Fn.SortBlock.C9057.IpW6Exit
import ZesuExec.Fn.SortBlock.C9057.IpW6Leaves3
import ZesuExec.Fn.SortBlock.C9057.IpS3Leaves1
import ZesuExec.Fn.SortBlock.C9057.IpW3Bw2
import ZesuExec.Fn.SortBlock.C9057.IpW5A

/-!
# `sort.block.block__anon_9057`: the drop's `blockSwap` loop into `mergeInternal` (S33 last)

`B9057+0x578c` alts 1 and 3 (`a0 = K − 1`) → `B9057+0x65d4` (`S3.ih2`, `ai = bi = 0`) when `lastA`
is longer than 512 and `B_split ≠ lastA.end`: the drop's `G3` as in `W6.exitD1`/`exitD3`, but the
run stores `mergeInternal`'s slots 40, 48, 56, 168, 176, 360 (all below 368), so the frame is kept
only from 368 on (`W6.exitD1L`/`exitD3L`) and the other slots slot by slot (`X8.slotsKeepE`). The
budget: `bE2`'s `2^11 + 128` spare against `ih2`'s `1940` (DECISIONS S33-21).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS neg)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

/-- A register of the run's final state, evaluated. -/
local macro "rd " h:term:max r:num : tactic =>
  `(tactic| (rw [ZesuExec.Fn.Rotate.reg_at $h $r]; simp only [SState.reg, Nat.reduceEqDiff, if_false,
    List.getD_cons_succ, List.getD_cons_zero]))

namespace X8

section
variable {m mh m' : Machine} {els : List Nat} {ss : SState}

/-- A frame slot untouched by the run's writes keeps its value (`lvU64Keep` for `W6.envE`). -/
theorem keepE (hm : Match (W6.envE m mh els) ss m') (hr : 0 < ss.regions.length) {off : Nat} {v : Word}
    (hk : lvKeepB ss.mem off = true) (h : FrameU64 mh (frame cfg m) off v) : FrameU64 m' (frame cfg m) off v := by
  simp only [lvKeepB, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hk, hfs⟩ := hk
  have hsl : C10553.slotR 0 off ss.mem = .keep := by split at hk <;> simp_all
  intro t ht
  have hb : (W6.envE m mh els).base 0 = frame cfg m := by simp [W6.envE, entryEnv, Env.base]
  have hb0 : ∀ x, (W6.envE m mh els).byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0 := fun _ => rfl
  rw [← hb, hm.mem 0 (off + t) hr (by simp [W6.envE, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_keep hsl ht, hb0, h t ht]
  rfl

theorem slotsKeepE (hm : Match (W6.envE m mh els) ss m') (hr : 0 < ss.regions.length) :
    ∀ {L : List (Nat × Word)}, (L.all fun p => lvKeepB ss.mem p.1) = true →
      SlotsAre mh (frame cfg m) L → SlotsAre m' (frame cfg m) L
  | [], _, _ => trivial
  | (o, v) :: L, hk, ⟨h1, h2⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact ⟨keepE hm hr hk.1 h1, slotsKeepE hm hr hk.2 h2⟩

/-- A slot the run writes (`lvU64Val` for `W6.envE`). -/
theorem valE (hm : Match (W6.envE m mh els) ss m') (hr : 0 < ss.regions.length)
    {off : Nat} {sv : Sym} {v : Word} (hsl : C10553.slotR 0 off ss.mem = .val sv)
    (hfs : off + 8 ≤ 13104) (hv : sv.eval (W6.envE m mh els) = v) : FrameU64 m' (frame cfg m) off v := by
  intro t ht
  have hb : (W6.envE m mh els).base 0 = frame cfg m := by simp [W6.envE, entryEnv, Env.base]
  rw [← hb, hm.mem 0 (off + t) hr (by simp [W6.envE, entryEnv, Env.size, cfg_fs]; omega),
    C10553.slotR_val hsl ht, hv]

end

end X8

namespace W6

/-- `exitD1` for a run that also writes frame slots below `lo`: the frame kept from `lo` on. -/
theorem exitD1L {m mh m' : Machine} {x : Vars} {Gr G Ch : Nat → Nat → Byte} {S0 lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hC : CacheIs m mh Ch) (hGe : G = bswapG Gr (ybs m x) (x 11) (x 12)) (hK : x 12 < yK m x)
    (hk0 : 0 < x 12) (hk1 : x 12 + 1 = yK m x) (hsep : ybs m x + yK m x ≤ x 11) (n1 : x 9 < ybs m x)
    (hl : x 11 + x 12 < len m)
    (hm : Match (envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) lS m')
    (hR0 : S0.regions = frameR cfg :: [ybs m x + x 12, x 11 + x 12, x 9, ybs m x].map (fun _ => elemW))
    (hso : SameOutside (InWritable (envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) S0) mh m')
    (hlen : 5 ≤ lS.regions.length) (hp : permB lS.mem 4 sw4 = true) {lo : Nat} (hlo : lo ≤ 392)
    (hfw : lowB lS.mem lo = true) (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) ∧
      CacheIs m m' Ch ∧ ∀ j, lo ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hlt : ∀ e ∈ [ybs m x + x 12, x 11 + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := pstep (σ := sw4) hpre hcom hm hR0 hso hlen hp hlo hfw h2 h8 hlt hs
  have hs3 : SliceIs cfg.E (len m) (ptr m) m'
      (swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9)) := by
    refine slice_of (σ := sw4) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_) (fun e he o ho => ?_)
    · rcases k with _ | _ | _ | _ | k
      · show swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9) (ybs m x + x 12) o = G (x 11 + x 12) o
        unfold swapE; ifs_omega
      · show swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9) (x 11 + x 12) o = G (ybs m x + x 12) o
        unfold swapE; ifs_omega
      · show swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9) (x 9) o = G (ybs m x) o
        unfold swapE; ifs_omega
      · show swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9) (ybs m x) o = G (x 9) o
        unfold swapE; ifs_omega
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · have e0 := he 0 (by simp); have e1 := he 1 (by simp); have e2 := he 2 (by simp); have e3 := he 3 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2 e3
      unfold swapE; ifs_omega
  have hG3 : swapE (swapE G (ybs m x + x 12) (x 11 + x 12)) (ybs m x) (x 9) =
      dropG Gr (ybs m x) (x 11) (x 9) (yK m x) := by
    rw [hGe, bswapG_succ Gr hK (.inl hsep), hk1]
  rw [hG3] at hs3
  exact ⟨hcm, hs3, cache_keepF hpre (fun j hj1 hj2 => hhi j (by omega) hj2) hC, hhi⟩

/-- `exitD3` for a run that also writes frame slots below `lo`. -/
theorem exitD3L {m mh m' : Machine} {x : Vars} {Gr G Ch : Nat → Nat → Byte} {S0 lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hC : CacheIs m mh Ch) (hGe : G = bswapG Gr (ybs m x) (x 11) (x 12)) (hbq : x 11 = ybs m x)
    (hk0 : 0 < x 12) (n1 : x 9 < ybs m x) (hl : ybs m x + x 12 < len m)
    (hm : Match (envE m mh [ybs m x + x 12, x 9, ybs m x]) lS m')
    (hR0 : S0.regions = frameR cfg :: [ybs m x + x 12, x 9, ybs m x].map (fun _ => elemW))
    (hso : SameOutside (InWritable (envE m mh [ybs m x + x 12, x 9, ybs m x]) S0) mh m')
    (hlen : 4 ≤ lS.regions.length) (hp : permB lS.mem 3 sw23 = true) {lo : Nat} (hlo : lo ≤ 392)
    (hfw : lowB lS.mem lo = true) (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) (K : Nat) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (dropG Gr (ybs m x) (x 11) (x 9) K) ∧
      CacheIs m m' Ch ∧ ∀ j, lo ≤ j → j < cfg.fs → m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hlt : ∀ e ∈ [ybs m x + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := pstep (σ := sw23) hpre hcom hm hR0 hso hlen hp hlo hfw h2 h8 hlt hs
  have hs3 : SliceIs cfg.E (len m) (ptr m) m' (swapE G (ybs m x) (x 9)) := by
    refine slice_of (σ := sw23) hpre hlt hs hw hch (by rw [cfg_fs]; omega) (fun k hk o ho => ?_) (fun e he o ho => ?_)
    · rcases k with _ | _ | _ | k
      · show swapE G (ybs m x) (x 9) (ybs m x + x 12) o = G (ybs m x + x 12) o
        unfold swapE; ifs_omega
      · show swapE G (ybs m x) (x 9) (x 9) o = G (ybs m x) o
        unfold swapE; ifs_omega
      · show swapE G (ybs m x) (x 9) (ybs m x) o = G (x 9) o
        unfold swapE; ifs_omega
      · simp only [List.length_cons, List.length_nil] at hk; omega
    · have e1 := he 1 (by simp); have e2 := he 2 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e1 e2
      unfold swapE; ifs_omega
  have hG3 : swapE G (ybs m x) (x 9) = dropG Gr (ybs m x) (x 11) (x 9) K := by
    rw [hGe, hbq, bswapG_self]; show swapE Gr _ _ = swapE (bswapG Gr _ _ K) _ _; rw [bswapG_self]
  rw [hG3] at hs3
  exact ⟨hcm, hs3, cache_keepF hpre (fun j hj1 hj2 => hhi j (by omega) hj2) hC, hhi⟩

end W6

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a1_1 :
    LeafGoal B9057.plan B9057.plan.cuts[392]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 1)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hne⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hsep := n5 hne
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD1 m mh = W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x] :=
    W6.envD1_eq (by omega) r1 r10 r11 r21
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hR, hB, hix, hDC⟩ := hD
  have hnf := W1.s2_not_first hctx hR hB hDC
  obtain ⟨-, hixn, hlbl, -, -, -, hbs⟩ := hR.1
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hlbl' : x 5 ≤ x 4 := hlbl
  have hSl : ybs m x - x 5 ≤ x 10 := hS.1
  have hSr : x 10 ≤ ybs m x := hS.2.1
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s248 : (Sym.init 0 248 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  have s240 : (Sym.init 0 240 8).eval (W6.envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) = ptr m + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, -, c3⟩ := hc
  dsimp only [S2.cs2d1, cs2, S2.env] at c0 c1 c3
  rw [hE] at c0 c1 c3
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : 513 ≤ yll m x := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at c1; omega
  have hYp : x 10 ≠ yla m x + yll m x := fun h => by rw [h] at c3; simp at c3
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d1, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', -⟩ := W6.exitD1L hpre hcom hs hC hGe hK hk0 hk1 hsep (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (lo := 368) (by omega) (by decide) rfl rfl
  have hslK := X8.slotsKeepE hm' (by decide) (by rfl) (W6.slotsD hsl hnf)
  have hnew : SlotsAre m' (frame cfg m) [(40, ip m (yla m x + yll m x)), (48, ip m (yla m x) + w 11),
      (56, w (yll m x)), (168, w (32 * yla m x)), (176, w (8 * yla m x)),
      (360, w (x 10 - (yla m x + yll m x)))] :=
    ⟨X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s304]; rw [S3.ev24 (by omega)]),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
        exact W3.ip11 m _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s328]; exact W5.w_sll5 _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s328]; exact W5.w_sll3 _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s304, s344]; exact wsub (by omega) (by omega)), trivial⟩
  have hslA := SlotsAre.append hslK hnew
  have hsl4 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (W6.z1213 x)) .ih2) := by
    simp only [S3.S3.slots, S3.iS2, ← List.append_assoc]; exact hslA
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (yla m x) + w 11 := by
    rd hm' 16; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
    exact W3.ip11 m _
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (yla m x + yll m x) := by
    rd hm' 17; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s304]; rw [S3.ev24 (by omega)]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (0 + 0) := by rd hm' 18; rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w 0 := by rd hm' 19; rfl
  have g30 : m'.reg (Fin.ofNat 32 30) = w 0 := by rd hm' 30; rfl
  obtain ⟨hMA, -, hMI⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .ih2) (s2vars (W6.z1213 x)) (s2vars_tail _) hpre he hcm hlv hip hsl4
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        ⟨show 512 < yll m x by omega, hMA, hMI (by show 512 < yll m x; omega)⟩,
        show 0 < yll m x by omega,
        show 0 < (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega⟩
      ⟨g16, g17, g18, g19, g30, trivial⟩ h8
  · show S3.S3.bud m m' .ih2 ≤ S2.bud m mh .d1 - (227 - 0)
    have kN := fun (o v : Nat) (hm : (o, w v) ∈ s2Base m x ++ S2.slots m x .d1) (hv : v < 2 ^ 64) hk =>
      And.intro ((S3.sN_val (L := [(o, w v)]) ⟨X8.keepE hm' (by decide) hk (hsl.get hm), trivial⟩
        (List.mem_singleton_self _)).trans (C10553.w_toNat hv)) (s2sN hsl hm hv)
    obtain ⟨a208, -⟩ := kN 208 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨-, b184⟩ := kN 184 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨a344, b344⟩ := kN 344 (x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a336, b336⟩ := kN 336 (ybs m x + yK m x) (by simp [S2.slots]) (by omega) (by decide)
    have a264 : S3.sN 264 m m' = sN2 264 m mh :=
      (S3.sN_val (L := [(264, w (x 7))]) ⟨X8.keepE hm' (by decide) (by decide)
        (hsl.get (by simp [S2.slots, s2Loop])), trivial⟩ (List.mem_singleton_self _)).trans
        (S3.sN_val hsl (by simp [S2.slots, s2Loop])).symm
    have a272 : S3.sN 272 m m' = sN2 272 m mh :=
      (S3.sN_val (L := [(272, w (x 8))]) ⟨X8.keepE hm' (by decide) (by decide)
        (hsl.get (by simp [S2.slots, s2Loop])), trivial⟩ (List.mem_singleton_self _)).trans
        (S3.sN_val hsl (by simp [S2.slots, s2Loop])).symm
    obtain ⟨a376, -⟩ := kN 376 (ybs m x - x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a312, b312⟩ := kN 312 (yK m x) (by simp [s2Base, ip3S]) (by omega) (by decide)
    obtain ⟨a328, b328⟩ := kN 328 (yla m x) (by simp [S2.slots, s2Head]) (by omega) (by decide)
    have a18 : S3.rN 18 m' = 0 := by unfold S3.rN; rw [g18]; rfl
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := by
      obtain ⟨v, hv⟩ : ∃ v, (112, v) ∈ s2Base m x ++ S2.slots m x .d1 := by
        simp [s2Base, ip3S, i1B, exists_or]
      unfold slS
      rw [MergeInPlace.u64_frame (X8.keepE hm' (by decide) (by decide) (hsl.get hv)),
        MergeInPlace.u64_frame (hsl.get hv)]
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, a328, b328, a18, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_578c_a3_1 :
    LeafGoal B9057.plan B9057.plan.cuts[394]! (B9057.plan.leavesAlt addr% B9057 + 0x578c 3)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr, h8⟩ := s2F_A8 hA
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hC, hD, hS, hM, hGe, hK, hCh, hk0, hbq⟩ := hP
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := s2d_nums hlv hip hctx hD hM hK
  have hl28 := lvLen hpre
  have hr' := hr
  simp only [S2.regs, RegsAre] at hr'
  obtain ⟨r1, r10, r11, r12, r21, -⟩ := hr'
  have hE : envD3 m mh = W6.envE m mh [ybs m x + x 12, x 9, ybs m x] := W6.envD3_eq (by omega) r1 r10 r21
  have hKe := s2K_le hlv hip
  have hel := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have hel' : ye m x ≤ len m := hel
  obtain ⟨hR, hB, hix, hDC⟩ := hD
  have hnf := W1.s2_not_first hctx hR hB hDC
  obtain ⟨-, hixn, hlbl, -, -, -, hbs⟩ := hR.1
  have hbsd : ybs m x = yla m x + yll m x + x 4 := rfl
  have hlbl' : x 5 ≤ x 4 := hlbl
  have hSl : ybs m x - x 5 ≤ x 10 := hS.1
  have hSr : x 10 ≤ ybs m x := hS.2.1
  have s304 : (Sym.init 0 304 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (yla m x + yll m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s328 : (Sym.init 0 328 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (yla m x) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots, s2Head]))
  have s344 : (Sym.init 0 344 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = w (x 10) :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [S2.slots]))
  have s248 : (Sym.init 0 248 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = ptr m :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  have s240 : (Sym.init 0 240 8).eval (W6.envE m mh [ybs m x + x 12, x 9, ybs m x]) = ptr m + w 11 :=
    C10553.init_frame (fun _ => rfl) (hsl.get (by simp [s2Base, ip3S, i1B, Lv.slots, lvBase]))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c0, c1, -, c3⟩ := hc
  dsimp only [S2.cs2d3, cs2, S2.env] at c0 c1 c3
  rw [hE] at c0 c1 c3
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval, s304, s328, s344] at c0 c1 c3
  change (mh.reg (Fin.ofNat 32 12) + BitVec.ofNat 64 18446744073709551615 == BitVec.ofNat 64 0) = true at c0
  rw [r12, W6.wdec (by omega) (by omega), beq_iff_eq] at c0
  have hk1 : x 12 + 1 = yK m x := by
    have := congrArg BitVec.toNat c0; simp only [w, BitVec.toNat_ofNat] at this; omega
  rw [W6.wsub (by omega)] at c1
  have hll5 : 513 ≤ yll m x := by
    simp only [BitVec.ult, w, BitVec.toNat_ofNat, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at c1; omega
  have hYp : x 10 ≠ yla m x + yll m x := fun h => by rw [h] at c3; simp at c3
  refine ⟨by simp, by simp only [cs2, S2.bud, bE2]; omega, fun m' hm' he hso => ?_⟩
  dsimp only [S2.cs2d3, cs2, S2.env] at hm' he hso
  simp only [ExitOk] at he
  rw [hE] at hm' hso
  obtain ⟨hcm, hs3, hC', -⟩ := W6.exitD3L hpre hcom hs hC hGe hbq hk0 (by omega) (by omega) hm' rfl hso
    (by decide) (by decide) (lo := 368) (by omega) (by decide) rfl rfl (yK m x)
  have hslK := X8.slotsKeepE hm' (by decide) (by rfl) (W6.slotsD hsl hnf)
  have hnew : SlotsAre m' (frame cfg m) [(40, ip m (yla m x + yll m x)), (48, ip m (yla m x) + w 11),
      (56, w (yll m x)), (168, w (32 * yla m x)), (176, w (8 * yla m x)),
      (360, w (x 10 - (yla m x + yll m x)))] :=
    ⟨X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s304]; rw [S3.ev24 (by omega)]),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
        exact W3.ip11 m _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s304, s328]; exact W6.wsub (by omega)),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s328]; exact W5.w_sll5 _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s328]; exact W5.w_sll3 _),
      X8.valE hm' (by decide) rfl (by decide) (by
        simp only [Sym.eval_bin, BinOp.eval, s304, s344]; exact wsub (by omega) (by omega)), trivial⟩
  have hslA := SlotsAre.append hslK hnew
  have hsl4 : SlotsAre m' (frame cfg m) (S3.S3.slots m (s2vars (W6.z1213 x)) .ih2) := by
    simp only [S3.S3.slots, S3.iS2, ← List.append_assoc]; exact hslA
  have g16 : m'.reg (Fin.ofNat 32 16) = ip m (yla m x) + w 11 := by
    rd hm' 16; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s240, s328]; rw [S3.ev24 (by omega)]
    exact W3.ip11 m _
  have g17 : m'.reg (Fin.ofNat 32 17) = ip m (yla m x + yll m x) := by
    rd hm' 17; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, s304]; rw [S3.ev24 (by omega)]
  have g18 : m'.reg (Fin.ofNat 32 18) = w (0 + 0) := by rd hm' 18; rfl
  have g19 : m'.reg (Fin.ofNat 32 19) = w 0 := by rd hm' 19; rfl
  have g30 : m'.reg (Fin.ofNat 32 30) = w 0 := by rd hm' 30; rfl
  obtain ⟨hMA, -, hMI⟩ := drop_start (E := cfg.E) (key := cfg.key) hctx.2.2 ⟨hR, hB, hix, hDC⟩ hS hM
  exit_intro
  all_goals dsimp only
  · exact he
  · exact S3.s3F_of (ph := .ih2) (s2vars (W6.z1213 x)) (s2vars_tail _) hpre he hcm hlv hip hsl4
      ⟨G1, Gp, Chr, Gr, Ch, _, hctx, hs3, hC', ⟨hR, hB, hix, hDC⟩, hS, hM,
        ⟨show 512 < yll m x by omega, hMA, hMI (by show 512 < yll m x; omega)⟩,
        show 0 < yll m x by omega,
        show 0 < (rowsAt cfg.E (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) (yla m x + yll m x)
          (x 10 - (yla m x + yll m x))).length by rw [S3.rows_len]; omega⟩
      ⟨g16, g17, g18, g19, g30, trivial⟩ h8
  · show S3.S3.bud m m' .ih2 ≤ S2.bud m mh .d3 - (227 - 0)
    have kN := fun (o v : Nat) (hm : (o, w v) ∈ s2Base m x ++ S2.slots m x .d3) (hv : v < 2 ^ 64) hk =>
      And.intro ((S3.sN_val (L := [(o, w v)]) ⟨X8.keepE hm' (by decide) hk (hsl.get hm), trivial⟩
        (List.mem_singleton_self _)).trans (C10553.w_toNat hv)) (s2sN hsl hm hv)
    obtain ⟨a208, -⟩ := kN 208 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨-, b184⟩ := kN 184 (ye m x) (by simp [s2Base]) (by omega) (by decide)
    obtain ⟨a344, b344⟩ := kN 344 (x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a336, b336⟩ := kN 336 (ybs m x + yK m x) (by simp [S2.slots]) (by omega) (by decide)
    have a264 : S3.sN 264 m m' = sN2 264 m mh :=
      (S3.sN_val (L := [(264, w (x 7))]) ⟨X8.keepE hm' (by decide) (by decide)
        (hsl.get (by simp [S2.slots, s2Loop])), trivial⟩ (List.mem_singleton_self _)).trans
        (S3.sN_val hsl (by simp [S2.slots, s2Loop])).symm
    have a272 : S3.sN 272 m m' = sN2 272 m mh :=
      (S3.sN_val (L := [(272, w (x 8))]) ⟨X8.keepE hm' (by decide) (by decide)
        (hsl.get (by simp [S2.slots, s2Loop])), trivial⟩ (List.mem_singleton_self _)).trans
        (S3.sN_val hsl (by simp [S2.slots, s2Loop])).symm
    obtain ⟨a376, -⟩ := kN 376 (ybs m x - x 10) (by simp [S2.slots]) (by omega) (by decide)
    obtain ⟨a312, b312⟩ := kN 312 (yK m x) (by simp [s2Base, ip3S]) (by omega) (by decide)
    obtain ⟨a328, b328⟩ := kN 328 (yla m x) (by simp [S2.slots, s2Head]) (by omega) (by decide)
    have a18 : S3.rN 18 m' = 0 := by unfold S3.rN; rw [g18]; rfl
    have b12 : rN2 12 mh = yK m x - x 12 := s2rN r12 (by omega)
    have hS1 : slS m m' = slS m mh := by
      obtain ⟨v, hv⟩ : ∃ v, (112, v) ∈ s2Base m x ++ S2.slots m x .d3 := by
        simp [s2Base, ip3S, i1B, exists_or]
      unfold slS
      rw [MergeInPlace.u64_frame (X8.keepE hm' (by decide) (by decide) (hsl.get hv)),
        MergeInPlace.u64_frame (hsl.get hv)]
    simp only [S3.S3.bud, S3.bM, S3.bF9, S3.pD, S3.psi9, S2.bud, bF2, bE2, psi2, bI0]
    rw [a208, b184, a344, b344, a336, b336, a264, a272, a376, a312, b312, a328, b328, a18, b12, hS1]
    cases (sN2 264 m mh != sN2 272 m mh) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

end ZesuExec.Fn.SortBlock.C9057
