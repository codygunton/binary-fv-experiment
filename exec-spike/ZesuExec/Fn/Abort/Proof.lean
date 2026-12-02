import ZesuExec.Fn.Abort.Spec
import ZesuExec.Fn.Abort.Image
import ZesuExec.Fn.SvcSteps

/-!
# `zisk_host.zkvm_abort` over its own image: `abort_spec_of`

Six `next` steps over `image`, each taken by hand: four compressed ones (`next_cStep`), the
4-byte `addi a7, x0, 93` (`next_exec`) and the compressed `c.li a0, 1`; `RunsIn.of_sub` carries
them to any image `img` that contains `image`. The two `c.sdsp` stores hit the frame
`[sp-16, sp)`, whose bytes `Pre` makes present.

At the `ecall` (`≡ 2 mod 4`) no image has a 4-byte instruction or a service word; given `img`'s
two parcels there (`hh`, `hh2`: the `ecall`), `next_cStop` shows that the machine stops and
`ziskExit` reads the `ecall`. `Image.Sub` carries transitions from `image` to `img` but not
their absence, so these two facts about `img` are hypotheses; `Final.lean` gives them at
`zesuImage` by kernel `decide`.
-/

namespace ZesuExec.Fn.Abort
open ZesuExec ZesuExec.Fn ZesuExec.Sym

theorem reg_advance2 (x : Machine) (j : Fin 32) : x.advance2.reg j = x.reg j := rfl
theorem reg_advance (x : Machine) (j : Fin 32) : x.advance.reg j = x.reg j := rfl
theorem pc_advance2 (x : Machine) : x.advance2.pc = x.pc + 2 := rfl
theorem pc_advance (x : Machine) : x.advance.pc = x.pc + 4 := rfl
theorem mem_advance2 (x : Machine) : x.advance2.mem = x.mem := rfl
theorem mem_advance (x : Machine) : x.advance.mem = x.mem := rfl

/-- A store of 8 bytes at `a` succeeds when they lie in RAM and are present. -/
theorem store8 {x : Machine} {a v : Word} (hw : Machine.writable a.toNat 8 = true)
    (hp : ∀ t < 8, (x.mem (BitVec.ofNat 64 (a.toNat + t))).isSome) :
    x.store a 8 v = some { x with mem := Machine.writeBytes x.mem a.toNat v 8 } := by
  unfold Machine.store
  rw [if_pos ⟨hw, Sym.readBytes_isSome_of hp⟩]

/-- No transition at the `ecall`. -/
theorem cStop_ecall {img : Image} (hh : img.half? ecallPc = some 0x73) :
    cStop img ecallPc = true := by
  have hf : fetchI img ecallPc = none := by unfold fetchI; rw [if_neg (by decide)]
  have hq : Svc.quiet img ecallPc = true := by
    unfold Svc.quiet ZesuExec.Svc.fetch; rw [if_neg (by decide)]
  unfold cStop; rw [hf, hq, hh]; decide

/-- The exit `ecall` is fetched at `ecallPc`. -/
theorem fetchAny_ecall {img : Image} (hh : img.half? ecallPc = some 0x73)
    (hh2 : img.half? (ecallPc + 2) = some 0) : Svc.fetchAny img ecallPc = some 0x73 := by
  unfold Svc.fetchAny; rw [if_pos (by decide), hh, hh2]

/-- The contract over any image that contains `image` and has the `ecall` at `ecallPc`. -/
theorem abort_spec_of (img : Image) (h : image.Sub img) (hh : img.half? ecallPc = some 0x73)
    (hh2 : img.half? (ecallPc + 2) = some 0) : Contract img := by
  intro m hpc ⟨_, hlo, hhi, hpres⟩
  simp only [Layout.ramLo, Layout.ramHi] at hlo hhi
  have hsx : Machine.sx (0xff0 : BitVec 12) = -16 := by decide
  have hfp : m.reg 2 + Machine.sx (0xff0 : BitVec 12) = m.reg 2 - 16 := by
    rw [hsx]; bv_omega
  have hsp16 : (m.reg 2 - 16).toNat = (m.reg 2).toNat - 16 := by
    have h16 : (16 : Word).toNat = 16 := rfl
    rw [BitVec.toNat_sub, h16]; omega
  have ha8 : (m.reg 2 - 16 + Machine.sx (8 : BitVec 12)).toNat = (m.reg 2).toNat - 8 := by
    have h8 : Machine.sx (8 : BitVec 12) = 8 := by decide
    rw [h8, BitVec.toNat_add, hsp16]; simp; omega
  have ha0 : (m.reg 2 - 16 + Machine.sx (0 : BitVec 12)).toNat = (m.reg 2).toNat - 16 := by
    have h0 : Machine.sx (0 : BitVec 12) = 0 := by decide
    rw [h0]; simpa using hsp16
  -- a byte of the frame, as `Pre` names it
  have hframe : ∀ t, t < 16 → (m.mem (BitVec.ofNat 64 ((m.reg 2).toNat - 16 + t))).isSome := by
    intro t ht
    have e : BitVec.ofNat 64 ((m.reg 2).toNat - 16 + t) =
        m.reg 2 - BitVec.ofNat 64 16 + BitVec.ofNat 64 t := by
      apply BitVec.eq_of_toNat_eq
      have h16 : (BitVec.ofNat 64 16).toNat = 16 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_sub, h16]; simp; omega
    rw [e]; exact hpres t ht
  have hwr : ∀ k, k ≤ 8 → Machine.writable ((m.reg 2).toNat - 16 + k) 8 = true := by
    intro k hk; simp [Machine.writable, Machine.inRange, Layout.ramLo, Layout.ramHi]; omega
  -- step 1: `c.addi sp, -16`
  obtain ⟨m1, hm1⟩ : ∃ x : Machine,
      x = (m.setReg 2 (m.reg 2 + Machine.sx (0xff0 : BitVec 12))).advance2 := ⟨_, rfl⟩
  have n0 : next image m = some (m1, 1) := by
    rw [next_cStep (i := .addi 2 2 0xff0) (by rw [hpc]; decide +kernel), hm1]; rfl
  have pc1 : m1.pc.toNat = entry + 2 := by
    rw [hm1, pc_advance2, Machine.setReg_pc, BitVec.toNat_add, hpc]; decide
  have r1 : ∀ j : Fin 32, m1.reg j = if j = 2 then m.reg 2 - 16 else m.reg j := by
    intro j; rw [hm1, reg_advance2, Machine.reg_setReg, hfp]; simp
  have mem1 : m1.mem = m.mem := by rw [hm1, mem_advance2, Machine.setReg_mem]
  -- step 2: `c.sdsp ra, 8(sp)`
  have a2 : (m1.reg 2 + Machine.sx (8 : BitVec 12)).toNat = (m.reg 2).toNat - 16 + 8 := by
    rw [r1]; simp only [if_true]; rw [ha8]; omega
  obtain ⟨m2, hm2⟩ : ∃ x : Machine, x = ({ m1 with
      mem := Machine.writeBytes m.mem ((m.reg 2).toNat - 16 + 8) (m.reg 1) 8 } : Machine).advance2 :=
    ⟨_, rfl⟩
  have n1 : next image m1 = some (m2, 1) := by
    rw [next_cStep (i := .sd 2 1 8) (by rw [pc1]; decide +kernel)]
    simp only [Machine.execC]
    rw [store8 (by rw [a2]; exact hwr 8 (by omega))
      (by rw [a2, mem1]; intro t ht; rw [Nat.add_assoc]; exact hframe _ (by omega))]
    rw [hm2, a2, mem1, r1 1]; rfl
  have pc2 : m2.pc.toNat = entry + 4 := by
    rw [hm2, pc_advance2]; show (m1.pc + 2).toNat = _
    rw [BitVec.toNat_add, pc1]; decide
  have r2 : ∀ j : Fin 32, m2.reg j = m1.reg j := fun j => by rw [hm2]; rfl
  have mem2 : m2.mem = Machine.writeBytes m.mem ((m.reg 2).toNat - 16 + 8) (m.reg 1) 8 := by
    rw [hm2]; rfl
  -- step 3: `c.sdsp s0, 0(sp)`
  have a3 : (m2.reg 2 + Machine.sx (0 : BitVec 12)).toNat = (m.reg 2).toNat - 16 + 0 := by
    rw [r2, r1]; simp only [if_true]; rw [ha0]; omega
  have hw8 : (m.reg 2).toNat - 16 + 8 + 8 ≤ 2 ^ 64 := by omega
  obtain ⟨m3, hm3⟩ : ∃ x : Machine, x = ({ m2 with
      mem := Machine.writeBytes m2.mem ((m.reg 2).toNat - 16 + 0) (m.reg 8) 8 } : Machine).advance2 :=
    ⟨_, rfl⟩
  have n2 : next image m2 = some (m3, 1) := by
    rw [next_cStep (i := .sd 2 8 0) (by rw [pc2]; decide +kernel)]
    simp only [Machine.execC]
    rw [store8 (by rw [a3]; exact hwr 0 (by omega)) (by
      rw [a3, mem2]; intro t ht
      rw [Sym.writeBytes_apply hw8]
      split
      · rfl
      · rw [Nat.add_assoc]; exact hframe _ (by omega))]
    rw [hm3, a3, r2, r1 8]; rfl
  have pc3 : m3.pc.toNat = entry + 6 := by
    rw [hm3, pc_advance2]; show (m2.pc + 2).toNat = _
    rw [BitVec.toNat_add, pc2]; decide
  have r3 : ∀ j : Fin 32, m3.reg j = m1.reg j := fun j => by rw [hm3]; exact r2 j
  have mem3 : m3.mem = Machine.writeBytes (Machine.writeBytes m.mem ((m.reg 2).toNat - 16 + 8)
      (m.reg 1) 8) ((m.reg 2).toNat - 16 + 0) (m.reg 8) 8 := by
    rw [hm3]; show Machine.writeBytes m2.mem _ _ _ = _; rw [mem2]
  -- step 4: `c.addi4spn s0, sp, 16`
  obtain ⟨m4, hm4⟩ : ∃ x : Machine,
      x = (m3.setReg 8 (m3.reg 2 + Machine.sx (16 : BitVec 12))).advance2 := ⟨_, rfl⟩
  have n3 : next image m3 = some (m4, 1) := by
    rw [next_cStep (i := .addi 8 2 16) (by rw [pc3]; decide +kernel), hm4]; rfl
  have pc4 : m4.pc.toNat = entry + 8 := by
    rw [hm4, pc_advance2, Machine.setReg_pc, BitVec.toNat_add, pc3]; decide
  have mem4 : m4.mem = m3.mem := by rw [hm4, mem_advance2, Machine.setReg_mem]
  -- step 5: `addi a7, x0, 93` (a 4-byte instruction)
  obtain ⟨m5, hm5⟩ : ∃ x : Machine,
      x = (m4.setReg 17 (m4.reg 0 + Machine.sx (93 : BitVec 12))).advance := ⟨_, rfl⟩
  have n4 : next image m4 = some (m5, 1) :=
    next_exec (i := .addi 17 0 93) (by rw [pc4]; decide) (by rw [pc4]; decide +kernel)
      (by rw [hm5]; rfl)
  have pc5 : m5.pc.toNat = entry + 0xc := by
    rw [hm5, pc_advance, Machine.setReg_pc, BitVec.toNat_add, pc4]; decide
  have mem5 : m5.mem = m3.mem := by rw [hm5, mem_advance, Machine.setReg_mem, mem4]
  -- step 6: `c.li a0, 1`
  obtain ⟨m6, hm6⟩ : ∃ x : Machine,
      x = (m5.setReg 10 (m5.reg 0 + Machine.sx (1 : BitVec 12))).advance2 := ⟨_, rfl⟩
  have n5 : next image m5 = some (m6, 1) := by
    rw [next_cStep (i := .addi 10 0 1) (by rw [pc5]; decide +kernel), hm6]; rfl
  have pc6 : m6.pc.toNat = ecallPc := by
    rw [hm6, pc_advance2, Machine.setReg_pc, BitVec.toNat_add, pc5]; decide
  have mem6 : m6.mem = m3.mem := by rw [hm6, mem_advance2, Machine.setReg_mem, mem5]
  have r17 : m6.reg 17 = BitVec.ofNat 64 Zisk.causeExit := by
    rw [hm6, reg_advance2, Machine.reg_setReg, if_neg (by decide), hm5, reg_advance,
      Machine.reg_setReg, if_pos (by decide), show m4.reg 0 = 0 from rfl]
    decide
  have r10 : m6.reg 10 = 1 := by
    rw [hm6, reg_advance2, Machine.reg_setReg, if_pos (by decide), show m5.reg 0 = 0 from rfl]
    decide
  refine ⟨6, m6, Nat.le_refl _,
    (RunsIn.step n0 (.step n1 (.step n2 (.step n3 (.step n4 (.step n5 .refl)))))).of_sub h,
    pc6, next_cStop (by rw [pc6]; exact cStop_ecall hh), r17, r10, ?_, ?_⟩
  · intro a ha
    simp only [InRange, hsp16] at ha
    rw [mem6, mem3, Sym.writeBytes_apply (by omega), if_neg (by omega),
      Sym.writeBytes_apply hw8, if_neg (by omega)]
  · unfold ziskExit
    rw [if_pos ⟨by rw [pc6]; exact fetchAny_ecall hh hh2, r17⟩]

end ZesuExec.Fn.Abort
