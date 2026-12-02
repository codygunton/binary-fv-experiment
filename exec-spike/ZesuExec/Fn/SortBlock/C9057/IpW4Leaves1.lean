import ZesuExec.Fn.SortBlock.C9057.IpW4Lib
import ZesuExec.Fn.SortBlock.C9057.IpS4Leaves4
import ZesuExec.Fn.SortBlock.C9057.QwLeaves6

/-!
# `sort.block.block__anon_9057`: the end of the final merge (S33 wave 2, W4)

* `B9057+0x496c` (`cp`, `mergeExternal` done) → `memcpy(items[la + ai + bi ..], cache[ai ..], ll − ai)`
  → `B9057+0x49b0`: the merge done (`mergedP_doneX`/`mergedP_doneY_cpy`), pair `j` finished
  (`fin_pair_merged9`);
* `B9057+0x49b0` (`dn`, `memcpy` returned) → the pair loop's `done` (`B9057+0x49bc`): `ra = B.end`.
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (ltBy MergeOf)
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR pa pb pe neg cpyG)
open ZesuExec.Fn.SortBlock.C9057.S4 ZesuExec.Fn.SortBlock.C9057.W4

set_option maxRecDepth 8000

namespace W4

/-- A slot listed on both machines reads the same. -/
theorem sN4_keep {m mh m' : Machine} {L : List (Nat × Word)} (hs : SlotsAre mh (frame cfg m) L)
    (hs' : SlotsAre m' (frame cfg m) L) {o : Nat} {v : Word} (h : (o, v) ∈ L) : sN4 o m m' = sN4 o m mh := by
  unfold sN4; rw [MergeInPlace.u64_frame (hs'.get h), MergeInPlace.u64_frame (hs.get h)]

/-- The level's floor, read off slot 112, on two machines with the same slots. -/
theorem bI0_keep {m mh m' : Machine} {g D s : Nat} {L : List (Nat × Word)}
    (hs : SlotsAre mh (frame cfg m) (ip3S m g D s ++ L)) (hs' : SlotsAre m' (frame cfg m) (ip3S m g D s ++ L)) :
    bI0 m m' = bI0 m mh := by
  have := sN4_keep hs hs' (o := 112) (v := w (lS m D g)) (by simp [ip3S, i1B])
  simp only [sN4] at this
  simp only [bI0, slS, this]

/-- `cpyG` of nothing. -/
theorem cpyG_zero (G Ch : Nat → Nat → Byte) (d s : Nat) : cpyG G Ch d s 0 = G := by
  funext e o; unfold cpyG; rw [if_neg (by omega)]

end W4

set_option maxHeartbeats 400000 in
theorem B9057.leaf_496c_0 : LeafGoal B9057.plan B9057.plan.cuts[317]! (B9057.plan.leaves addr% B9057 + 0x496c)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := w4F_A hA
  have hl28 := lvLen hpre
  obtain ⟨hle, hel, hal, hb2⟩ := s4_fin_bounds hP hlv hip.2.2
  simp only [W4.Ph.regs, RegsAre] at hr
  obtain ⟨r18, r19, r26, r27, -⟩ := hr
  obtain ⟨G1, Gp, Chr, Gr, Ch, G, hctx, hs, hch, hri, hix, ⟨h5, hma, hmx⟩, hend⟩ := hP
  have hai : x 10 ≤ yll m x := hma.2.1
  have hbi : x 11 ≤ ye m x - (yla m x + yll m x) := by
    have := hma.2.2.1; rw [s4_len_rowsAt] at this; exact this
  have hba : (yP m x).b2e ≤ yla m x := by
    have := hctx.2.2; obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := this; exact Nat.le_trans h hal
  refine ⟨by simp, by simp only [W4.Ph.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [w4S, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have hs' : SliceIs cfg.E (len m) (ptr m) m' G := hs.keep fun _ _ _ _ => hall _
  have hC' : CacheIs m m' Ch := cache_frame hk hch
  have g1 : m'.reg 1 = w addr% B9057 + 0x49b0 := Rotate.reg_at hm' 1
  have e27 : (Sym.var 27).eval (envF cfg m mh) = ip m 0 := by
    rw [vF (by decide) r27]; simp [ip]
  have g10 : m'.reg 10 = ip m (0 + (yla m x + x 10 + x 11)) :=
    (Rotate.reg_at hm' 10).trans (addIp e27 (w24s (vF (by decide) r18) (by omega)))
  have g11 : m'.reg 11 = cpk m (0 + x 10) :=
    (Rotate.reg_at hm' 11).trans (addCpk cpkS (w24s (vF (by decide) r19) (by omega)))
  have g12 : m'.reg 12 = w (24 * (yll m x - x 10)) :=
    (Rotate.reg_at hm' 12).trans (w24s (subS (vF (by decide) r26) (vF (by decide) r19) hai (by omega)) (by omega))
  rw [Nat.zero_add] at g10 g11
  exit_intro
  all_goals dsimp only
  · exact he
  · exact cpyQ_pre9 hpre hcom' hs' hC' false g10 g11 g12 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by unfold RetAligned; rw [g1]; decide)
  all_goals rename_i m'' hpost
  all_goals change ziskMemcpy m' = some m'' at hpost
  all_goals obtain ⟨hcom'', hI'', hC'', hfk, hrk⟩ := cpyCI9 hpre hcom' hpost hs' hC' g10 g11 g12 (by omega) (by omega)
  all_goals have hpc'' : m''.pc.toNat = addr% B9057 + 0x49b0 := by rw [memcpy_eq hpost]; dsimp only; rw [g1]; decide
  all_goals have hsl'' := slots_frame hfk (by simp [w4S, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl'
  · exact hpc''
  · have hM : MergedP cfg.E cfg.key (yP m x) Gr (cpyG G Ch (yla m x + x 10 + x 11) (x 10) (yll m x - x 10))
        (yla m x) (yll m x) (yL m x Gp) (yYf m x Gr) (yla m x + yll m x + (yYf m x Gr).length) := by
      rcases hend with hX | hY
      · rw [hX, Nat.sub_self, W4.cpyG_zero]
        rw [hX] at hma
        exact mergedP_doneX hma (fun _ => hmx) (fun h => absurd h (by omega))
      · rw [hY] at hma ⊢
        exact mergedP_doneY_cpy hma hmx h5 hba
    have hM' := C10553.MergedP.of_eq hM (show yla m x + yll m x + (yYf m x Gr).length = ye m x by
      rw [s4_len_rowsAt]; exact Nat.add_sub_cancel' hle)
    have hit := fin_pair_merged9 hpre hlv hip hctx hri hix hM' hI''
    exact w4F_of (ph := .dn) (vars13 x) (vars13_tail x) hpre hpc'' hcom'' hlv hip hsl'' hit
      ⟨(hrk 27).trans ((Rotate.reg_at hm' 27).trans r27), trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [w4S]) (by omega)
    have h208' : sN4 208 m m'' = ye m x := s4sN hsl'' (by simp [w4S]) (by omega)
    simp only [W4.Ph.bud, bF9, W4.bI0_keep hsl hsl'', h208, h208', Callee.memcpy]
    omega

set_option maxHeartbeats 400000 in
theorem B9057.leaf_49b0_0 : LeafGoal B9057.plan B9057.plan.cuts[318]! (B9057.plan.leaves addr% B9057 + 0x49b0)[0]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, hsl, hP, hr⟩ := w4F_A hA
  have hl28 := lvLen hpre
  have hel : ye m x ≤ len m := (C10553.pair_bounds hlv hip.2.2).2.2.1
  have s208 := lvSlot hsl (off := 208) (v := w (ye m x)) (by simp [w4S])
  simp only [W4.Ph.regs, RegsAre] at hr
  obtain ⟨r27, -⟩ := hr
  refine ⟨by simp, by simp only [W4.Ph.bud]; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hall := lvStepNil hpre hcom hm' hso rfl (by decide)
  have hcom' := (lvStepF hpre hcom hm' hso ⟨rfl, rfl, rfl, rfl⟩).1
  have hk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := fun j _ => hall _
  have hsl' := slots_frame hk (by simp [w4S, ip3S, i1B, Lv.slots, lvBase, ipPull, IpH9.slots]) hsl
  have g1 : m'.reg (Fin.ofNat 32 1) = w (ye m x) := by rw [Rotate.reg_at hm' 1]; exact s208
  exit_intro
  all_goals dsimp only
  · exact he
  · refine ih9F_iff.mpr ⟨x 0, x 1, x 2, x 3, hpre, he, hcom', hlv, hip, ?_, ?_, ?_⟩
    · have h' : SlotsAre m' (frame cfg m) ((ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0) ++
          [(208, w (ye m x))]) := by
        simpa only [w4S, List.append_assoc] using hsl'
      exact SlotsAre.left h'
    · obtain ⟨G1, Gc, h1, h2, h3⟩ := hP
      exact ⟨G1, Gc, h1, h2, h3.keep fun _ _ _ _ => hall _⟩
    · exact ⟨g1, (Rotate.reg_at hm' 27).trans r27, trivial⟩
  · have h208 : sN4 208 m mh = ye m x := s4sN hsl (by simp [w4S]) (by omega)
    simp only [W4.Ph.bud, bF9, bPq, bI0_same hall, h208]
    rw [show m'.reg 1 = m'.reg (Fin.ofNat 32 1) from rfl, g1]
    simp only [w, BitVec.toNat_ofNat]
    omega

end ZesuExec.Fn.SortBlock.C9057
