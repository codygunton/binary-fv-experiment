import ZesuExec.Fn.SortBlock.C9057.NetLoop
import ZesuExec.Fn.SortBlock.C9057.LvHead

/-!
# `sort.block.block__anon_9057`: the networks' end → the first level head (programme plan S28)

Leaf 1 of the network loop's range end `B9057+0x20c` (`decimal ≥ len`, `len ≥ 8`; the form
`nf8006ba64` of `C9057/NetVc.lean`): the run sets up the merge levels' frame slots (`B9057+0x190c`
…) and reaches the level head `B9057+0x1a18` with group size 1: the networks' invariant after `D`
ranges is the levels' invariant at group size 1 (`minv_of_loop`; 10553's `leaf_288_1`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS lR)

set_option maxRecDepth 4000

theorem B9057.leaf_20c_1 : LeafGoal B9057.plan B9057.plan.cuts[15]! (B9057.plan.leaves addr% B9057 + 0x20c)[1]! := by
  leaf_intro
  intro m mh hA hc
  obtain ⟨k, D, x2, hpre, hpc, hcom, hlo, hn, hsl, hP, hr1, hr2⟩ := netF_iff.mp hA
  replace hr2 := regsAre_nj (n' := 0) (j' := 0) (by decide) hr2
  replace hsl := slotsOk_nj (n' := 0) (j' := 0) (by decide) hsl
  have hR0 := hr2
  simp only [RegsAre, List.map, NT.eval] at hR0
  obtain ⟨h18, h19, h25, h26, -⟩ := hR0
  have s104 := slot_eval (off := 104) (t := .ln) hsl (by decide)
  have s112 := slot_eval (off := 112) (t := .dS) hsl (by decide)
  have s120 := slot_eval (off := 120) (t := .dD) hsl (by decide)
  have s248 := slot_eval (off := 248) (t := .ptrc 0) hsl (by decide)
  simp only [NT.eval] at s104 s112 s120 s248
  have hr := sR_lt hlo
  have hS := S_bounds hlo
  have hl28 := len_lt hpre
  have hsucc := decAt_succ (S := sS m D) hr k
  have hdec : mh.reg (Fin.ofNat 32 18) + (Sym.init 0 112 8).eval (envF cfg m mh) +
      mh.reg (Fin.ofNat 32 25) = w (dec m D (k + 1)) := by
    rw [h18, h25, s112]
    simp only [dec, hsucc]
    by_cases h : numAt (sR m D) D k + sR m D < D <;>
      simp [nc, num, h, w, BitVec.ofNat_add, Nat.add_assoc, BitVec.add_assoc]
  have hc0 := hc _ List.mem_cons_self
  have hc1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [SBool.eval, Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval,
    envF_vars cfg m mh _ (by decide : 18 < 32), envF_vars cfg m mh _ (by decide : 25 < 32)] at hc0 hc1
  rw [hdec, s104] at hc0
  rw [s104] at hc1
  have hdl := dec_le_len hlo
  have hge : len m ≤ dec m D (k + 1) := by
    simp [BitVec.ult, w] at hc0; omega
  have h8 : 8 ≤ len m := by
    simp [BitVec.ult, w] at hc1; omega
  have hk : k + 1 = D := by
    rcases Nat.lt_or_ge (k + 1) D with h' | h'
    · have := decAt_lt_len (S := sS m D) hr (by omega) h'
      rw [← len_eq hlo] at this; simp only [dec] at hge; omega
    · have := hlo.2.2.2.1; omega
  have hlv : LvOk m 1 D := ⟨hlo.1, hlo.2.1, hlo.2.2.1, hlo.2.2.2.2, by decide,
    by have := hlo.2.2.1; omega, by decide⟩
  have hb0 := bN_dc (rd := 18) (L := 64) hr2 (by decide) hpre hlo
  refine ⟨by simp, by dsimp only; rw [hb0]; unfold netB; omega, fun m' hm' he hso => ?_⟩
  dsimp only at hm' he hso
  simp only [ExitOk] at he
  have hst := stepF_net hpre hcom hm' hso ⟨rfl, by decide, rfl, rfl⟩
  have hlS : lS m D 1 = sS m D := by simp [C10553.lS, decAt, Nat.div_eq_of_lt hr]
  have hlR : lR m D 1 = sR m D := by simp [C10553.lR, numAt, Nat.mod_eq_of_lt hr]
  have hp0 : ptr m + w 0 = ptr m := by simp [w]
  simp only [SlotsOk, List.map, NT.eval, hp0] at hsl
  obtain ⟨f104, -, f120, f128, f248, -⟩ := hsl
  have v248 : ∀ c : Nat, (Sym.bin .add (.init 0 248 8) (.lit c)).eval (envF cfg m mh) = ptr m + w c := by
    intro c; simp only [Sym.eval_bin, Sym.eval_lit, BinOp.eval, s248, hp0]
  have hsl' : SlotsAre m' (frame cfg m) (Lv.slots m 1 D .head) := by
    simp only [Lv.slots, lvBase, hlR]
    refine SlotsAre.append ⟨?_, lvU64Keep hm' (by decide) (by rfl) f104, lvU64Keep hm' (by decide) (by rfl) f120,
      ?_, ?_, ?_, ?_, ?_, lvU64Keep hm' (by decide) (by rfl) f248, ?_, trivial⟩
      ⟨lvU64Keep hm' (by decide) (by rfl) f128, trivial⟩
    · exact lvU64Val hm' (by decide) (off := 0) (sv := .lit 0x4000000000000000) rfl (by decide) rfl
    · exact lvU64Val hm' (by decide) (off := 136) (sv := .bin .add (.init 0 248 8) (.lit 0x17)) rfl
        (by decide) (v248 _)
    · exact lvU64Val hm' (by decide) (off := 144)
        (sv := .bin .add (.init 0 248 8) (.lit (2 ^ 64 - 48))) rfl (by decide) (v248 _)
    · exact lvU64Val hm' (by decide) (off := 152) (sv := .bin .add (.init 0 248 8) (.lit 0x2f)) rfl
        (by decide) (v248 _)
    · exact lvU64Val hm' (by decide) (off := 224)
        (sv := .bin .add (.init 0 248 8) (.lit (2 ^ 64 - 12))) rfl (by decide) (v248 _)
    · exact lvU64Val hm' (by decide) (off := 240) (sv := .bin .add (.init 0 248 8) (.lit 0xb)) rfl
        (by decide) (v248 _)
    · exact lvU64Val hm' (by decide) (off := 256)
        (sv := .bin .add (.init 0 248 8) (.lit (2 ^ 64 - 24))) rfl (by decide) (v248 _)
  have g24 : m'.reg (Fin.ofNat 32 24) = w (lS m D 1) := by
    rw [Rotate.reg_at hm' 24, hlS]; exact s112
  exit_intro
  all_goals dsimp only
  · exact he
  · refine lvF_iff.mpr ⟨1, D, hpre, he, hst.1, hlv, hsl', ?_, ?_⟩
    · obtain ⟨Gc, hi, hs⟩ := invItems_keep_mem hst.2 hP
      simp only [if_true, hk] at hi
      exact ⟨Gc, minv_of_loop hr hi, hs⟩
    · simp only [Lv.regs, RegsAre]
      exact ⟨(Rotate.reg_at hm' 9).trans (v248 _), (Rotate.reg_at hm' 18).trans s104,
        (Rotate.reg_at hm' 22).trans s120, g24, (Rotate.reg_at hm' 27).trans (s248.trans hp0), trivial⟩
  · rw [hb0]; unfold bLv netB
    rw [lvH_b24 hlv (lvLen hpre) g24, hlS]
    omega

end ZesuExec.Fn.SortBlock.C9057
