import ZesuExec.Fn.SortBlock.C10553.Ip3FormsB

/-!
# `sort.block.block__anon_10553`: the pair loop's cut lemmas, generic (programme plan S28, P3)

The facts `CutOK` needs, once per form family (the plan indices are assigned at integration):

* `ih_cut`: the head family `ihF` (state `SF`);
* `i3_cut`: an interior phase starting in `SF`;
* `i3_cut_bk`: an interior phase starting in a byte-loop state `SBK` (the two current bytes
  distinct item bytes, as the phase's registers and `x 12 … x 15` give them; the level's facts
  `LvOk`/`IpOk` are available for the bounds);
* `i3_cut_b1`: the one-byte loop state `SB1` (`blockSwap` of a block with itself, `b450b`);
* `cu3_cut`: an unreachable cut (assertion `False`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.Rotate (SliceIs)
open ZesuExec.Fn.SortBlock.Rotate (RegsAre)

theorem ih_cut {pc : Nat} {ph : IpH} {m mh : Machine} (hA : (ihF pc ph).A m mh) :
    Env.WF (envF cfg m mh) (SF cfg) ∧ Match (envF cfg m mh) (SF cfg) mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = pc := by
  obtain ⟨_, _, _, _, hpre, hpc, hcom, -⟩ := ihF_iff.mp hA
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem i3_cut {ph : I3} {m mh : Machine} (hS : ph.S = SF cfg) (hE : ph.env m mh = envF cfg m mh)
    (hA : (i3F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨_, hpre, hpc, hcom, -⟩ := i3F_A hA
  rw [hS, hE]
  exact ⟨(cutF_facts hpre hcom).1, (cutF_facts hpre hcom).2, hcom.1, hpc⟩

theorem i3_cut_bk {ph : I3} {m mh : Machine} {r0 r1 : Nat} {k0 k1 : Option Nat}
    (hS : ph.S = SBK cfg r0 k0 r1 k1) (hE : ph.env m mh = envBK cfg r0 k0 r1 k1 m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8)
    (h12 : r1 ≠ 2) (h18 : r1 ≠ 8)
    (hbytes : ∀ x : Vars, Pre cfg m → Common cfg m mh → LvOk m (x 0) (x 1) →
      IpOk m (x 0) (x 1) (x 3) (x 2) → ph.P m mh x → RegsAre mh (ph.regs m x) →
      ∃ qx qy G, qx < cfg.E * len m ∧ qy < cfg.E * len m ∧ qx ≠ qy ∧
        SliceIs cfg.E (len m) (ptr m) mh G ∧
        bkAddr mh r0 k0 = ptr m + w qx ∧ bkAddr mh r1 k1 = ptr m + w qy)
    (hA : (i3F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hR⟩ := i3F_A hA
  obtain ⟨qx, qy, G, hx, hy, hxy, hs, hbx, hby⟩ := hbytes x hpre hcom hlv hip hP hR
  rw [hS, hE]
  have := cutBK_facts hpre hcom h0 h1 h01 h02 h08 h12 h18 hx hy hxy hs hbx hby
  exact ⟨this.1, this.2, hcom.1, hpc⟩

theorem i3_cut_b1 {ph : I3} {m mh : Machine} {r0 r1 : Nat} {k0 : Option Nat}
    (hS : ph.S = SB1 cfg r0 k0 r1) (hE : ph.env m mh = envB1 cfg r0 k0 m mh)
    (h0 : r0 < 32) (h1 : r1 < 32) (h01 : r0 ≠ r1) (h02 : r0 ≠ 2) (h08 : r0 ≠ 8)
    (h12 : r1 ≠ 2) (h18 : r1 ≠ 8)
    (hbyte : ∀ x : Vars, Pre cfg m → Common cfg m mh → LvOk m (x 0) (x 1) →
      IpOk m (x 0) (x 1) (x 3) (x 2) → ph.P m mh x → RegsAre mh (ph.regs m x) →
      ∃ qx G, qx < cfg.E * len m ∧ SliceIs cfg.E (len m) (ptr m) mh G ∧
        bkAddr mh r0 k0 = ptr m + w qx ∧ mh.reg (Fin.ofNat 32 r1) = ptr m + w qx)
    (hA : (i3F ph).A m mh) :
    Env.WF (ph.env m mh) ph.S ∧ Match (ph.env m mh) ph.S mh ∧
      RodataLoaded imageC mh ∧ mh.pc.toNat = ph.pc := by
  obtain ⟨x, hpre, hpc, hcom, hlv, hip, -, hP, hR⟩ := i3F_A hA
  obtain ⟨qx, G, hx, hs, hbx, hby⟩ := hbyte x hpre hcom hlv hip hP hR
  rw [hS, hE]
  have := cutB1_facts hpre hcom h0 h1 h01 h02 h08 h12 h18 hx hs hbx hby
  exact ⟨this.1, this.2, hcom.1, hpc⟩

/-- An item byte's address: `ip m e + w k = ptr m + w (E·e + k)`. -/
theorem ip_byte (m : Machine) (e k : Nat) : ip m e + w k = ptr m + w (cfg.E * e + k) := by
  rw [ip, add_w_add, cfgE]

theorem cu3_cut {pc : Nat} {S : SState} {env : Machine → Machine → Env} {m mh : Machine}
    (hA : (cu3 pc S env).A m mh) : False := hA

end ZesuExec.Fn.SortBlock.C10553
