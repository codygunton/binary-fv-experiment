import ZesuExec.Fn.SortBlock.C9057.IpW6Leaves2
import ZesuExec.Fn.SortBlock.C9057.IpW1Lib

/-!
# `sort.block.block__anon_9057`: the exit of the drop's `blockSwap(blockA.start, minA, K)` loop (S33 wave 2, W6)

`B9057+0x578c` with `a2 = 1` (`a0 = K − 1`, alts 1 and 3): the last element exchanged, then
`items[blockA.start]` (`ra`, reloaded from slot 384) with `items[indexA]` (`s5`): the items are the
drop's `G3 = dropG Gr bs mn ix K` (`exitD1` for `minA ≠ blockA.start`, `exitD3` for equal), the frame
kept (no frame write on these paths). `slotsD`: segment 3's slots of the drop's merges (`pS ++ dS`)
from segment 2's slots of the loop (`lastB.end = blockA.start` once a roll or drop happened,
`W1.s2_not_first`).
-/

namespace ZesuExec.Fn.SortBlock.C9057
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.SortBlock.MergeInPlace (SlotsAre FrameU64)
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)
open ZesuExec.Fn.SortBlock.C10553 (LvOk lS neg)
open ZesuExec.Fn.SortBlock.C9057.S2

set_option maxRecDepth 8000

namespace W6

/-- Regions 1 ↔ 2 and 3 ↔ 4. -/
def sw4 (r : Nat) : Nat := if r = 1 then 2 else if r = 2 then 1 else if r = 3 then 4 else if r = 4 then 3 else r

/-- Regions 2 ↔ 3. -/
def sw23 (r : Nat) : Nat := if r = 2 then 3 else if r = 3 then 2 else r

/-- `x` with `x 12 = x 13 = 0`. -/
def z1213 (x : Vars) : Vars := fun j => if j = 12 then 0 else if j = 13 then 0 else x j

theorem neg_w {n : Nat} (_h : n < 2 ^ 64) : BitVec.ofNat 64 0 - w n = neg n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [neg, w, BitVec.toNat_ofNat]; omega

theorem wsub {a b : Nat} (h : a + b < 2 ^ 64) : w (a + b) - w a = w b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [w, BitVec.toNat_ofNat]; omega

/-- The S3 slots of a drop's merge start, from the drop's `blockSwap` loop's (`d1`/`d3`). -/
theorem slotsD {m mh : Machine} {x : Vars} (hsl : SlotsAre mh (frame cfg m) (s2Base m x ++ S2.slots m x .d1))
    (hnf : ¬ (x 9 = 0 ∧ x 4 = 0)) :
    SlotsAre mh (frame cfg m) ((ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++
      [(208, w (ye m x))]) ++ [(184, w (ye m x)), (8, w (ye m x - yK m x)), (264, w (x 7)),
      (272, w (x 8)), (24, ip m (x 7)), (352, w (x 6)), (296, w (x 9)), (328, w (yla m x)),
      (304, w (yla m x + yll m x)), (320, w (ybs m x)), (336, w (ybs m x + yK m x)), (344, w (x 10)),
      (288, w (ybs m x)), (376, w (ybs m x - x 10)), (384, ip m (ybs m x))]) := by
  have hb : SlotsAre mh (frame cfg m) (ip3S m (x 0) (x 1) (x 3) ++ IpH9.slots m (x 0) (x 1) (x 2) .b0 ++
      [(184, w (ye m x)), (208, w (ye m x))]) :=
    SlotsAre.left (L' := S2.slots m x .d1) hsl
  have h208 : SlotsAre mh (frame cfg m) [(208, w (ye m x))] := ⟨hsl.get (by simp [s2Base]), trivial⟩
  have g288 : FrameU64 mh (frame cfg m) 288 (w (ybs m x)) := by
    have := hsl.get (off := 288) (v := w (ylb1 m x)) (by simp [S2.slots])
    rwa [ylb1, if_neg hnf] at this
  exact SlotsAre.append (SlotsAre.append (SlotsAre.left hb) h208)
    ⟨hsl.get (by simp [s2Base]), hsl.get (by simp [S2.slots, s2Loop]), hsl.get (by simp [S2.slots, s2Loop]),
      hsl.get (by simp [S2.slots, s2Loop]), hsl.get (by simp [S2.slots, s2Loop]),
      hsl.get (by simp [S2.slots, s2Head]), hsl.get (by simp [S2.slots, s2Head]),
      hsl.get (by simp [S2.slots, s2Head]), hsl.get (by simp [S2.slots, s2Head]),
      hsl.get (by simp [S2.slots, s2Head]), hsl.get (by simp [S2.slots]), hsl.get (by simp [S2.slots]),
      g288, hsl.get (by simp [S2.slots]), hsl.get (by simp [S2.slots]), trivial⟩

/-- The exit of the `blockSwap` loop from `d1` (`minA ≠ blockA.start`, last element `a0 = K − 1`) and
the swap of `items[blockA.start]` with `items[indexA]`: the items `dropG`, the frame kept. -/
theorem exitD1 {m mh m' : Machine} {x : Vars} {Gr G Ch : Nat → Nat → Byte} {S0 lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hC : CacheIs m mh Ch) (hGe : G = bswapG Gr (ybs m x) (x 11) (x 12)) (hK : x 12 < yK m x)
    (hk0 : 0 < x 12) (hk1 : x 12 + 1 = yK m x) (hsep : ybs m x + yK m x ≤ x 11) (n1 : x 9 < ybs m x)
    (hl : x 11 + x 12 < len m)
    (hm : Match (envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) lS m')
    (hR0 : S0.regions = frameR cfg :: [ybs m x + x 12, x 11 + x 12, x 9, ybs m x].map (fun _ => elemW))
    (hso : SameOutside (InWritable (envE m mh [ybs m x + x 12, x 11 + x 12, x 9, ybs m x]) S0) mh m')
    (hlen : 5 ≤ lS.regions.length) (hp : permB lS.mem 4 sw4 = true) (hfw : lowB lS.mem 0 = true)
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (dropG Gr (ybs m x) (x 11) (x 9) (yK m x)) ∧
      CacheIs m m' Ch ∧ ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hlt : ∀ e ∈ [ybs m x + x 12, x 11 + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := pstep (σ := sw4) hpre hcom hm hR0 hso hlen hp (lo := 0) (by omega) hfw h2 h8 hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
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
  exact ⟨hcm, hs3, cache_keepF hpre (fun j _ hj => hfk j hj) hC, hfk⟩

/-- The same from `d3` (`minA = blockA.start`: the loop's element swapped with itself). -/
theorem exitD3 {m mh m' : Machine} {x : Vars} {Gr G Ch : Nat → Nat → Byte} {S0 lS : SState}
    (hpre : Pre cfg m) (hcom : Common cfg m mh) (hs : SliceIs cfg.E (len m) (ptr m) mh G)
    (hC : CacheIs m mh Ch) (hGe : G = bswapG Gr (ybs m x) (x 11) (x 12)) (hbq : x 11 = ybs m x)
    (hk0 : 0 < x 12) (n1 : x 9 < ybs m x) (hl : ybs m x + x 12 < len m)
    (hm : Match (envE m mh [ybs m x + x 12, x 9, ybs m x]) lS m')
    (hR0 : S0.regions = frameR cfg :: [ybs m x + x 12, x 9, ybs m x].map (fun _ => elemW))
    (hso : SameOutside (InWritable (envE m mh [ybs m x + x 12, x 9, ybs m x]) S0) mh m')
    (hlen : 4 ≤ lS.regions.length) (hp : permB lS.mem 3 sw23 = true) (hfw : lowB lS.mem 0 = true)
    (h2 : lS.reg 2 = .ptr 0 0) (h8 : lS.reg 8 = .ptr 0 cfg.fs) (K : Nat) :
    Common cfg m m' ∧ SliceIs cfg.E (len m) (ptr m) m' (dropG Gr (ybs m x) (x 11) (x 9) K) ∧
      CacheIs m m' Ch ∧ ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) := by
  have hlt : ∀ e ∈ [ybs m x + x 12, x 9, ybs m x], e < len m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> omega
  obtain ⟨hcm, hw, hch, hhi⟩ := pstep (σ := sw23) hpre hcom hm hR0 hso hlen hp (lo := 0) (by omega) hfw h2 h8 hlt hs
  have hfk : ∀ j < cfg.fs, m'.mem (frame cfg m + w j) = mh.mem (frame cfg m + w j) :=
    fun j hj => hhi j (Nat.zero_le _) hj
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
  exact ⟨hcm, hs3, cache_keepF hpre (fun j _ hj => hfk j hj) hC, hfk⟩

theorem envD1_eq {m mh : Machine} {bs mn ix k : Nat} (hk : 24 * k < 2 ^ 64)
    (r1 : mh.reg (Fin.ofNat 32 1) = ip m bs) (r10 : mh.reg (Fin.ofNat 32 10) = w k)
    (r11 : mh.reg (Fin.ofNat 32 11) = ip m (mn + k) + w 11) (r21 : mh.reg (Fin.ofNat 32 21) = ip m ix) :
    envD1 m mh = envE m mh [bs + k, mn + k, ix, bs] := by
  have e11 : mh.reg 11 - w 11 = ip m (mn + k) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, r11]
    exact BitVec.add_sub_cancel _ _
  have eC : dCur mh = ip m (bs + k) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  simp only [envD1, envE, List.map_cons, List.map_nil, e11, eC]
  rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]

theorem envD3_eq {m mh : Machine} {bs ix k : Nat} (hk : 24 * k < 2 ^ 64)
    (r1 : mh.reg (Fin.ofNat 32 1) = ip m bs) (r10 : mh.reg (Fin.ofNat 32 10) = w k)
    (r21 : mh.reg (Fin.ofNat 32 21) = ip m ix) :
    envD3 m mh = envE m mh [bs + k, ix, bs] := by
  have eC : dCur mh = ip m (bs + k) := by
    unfold dCur
    rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, r10]
    simp only [w, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact s2ip_add _ _
  simp only [envD3, envE, List.map_cons, List.map_nil, eC]
  rw [show (1 : Fin 32) = Fin.ofNat 32 1 from rfl, r1, show (21 : Fin 32) = Fin.ofNat 32 21 from rfl, r21]

end W6

end ZesuExec.Fn.SortBlock.C9057
