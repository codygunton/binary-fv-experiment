import ZesuExec.Fn.SortBlock.Spec
import ZesuExec.Fn.SortBlock.Ctx
import ZesuExec.Fn.SortBlock.RotCuts
import ZesuExec.Fn.Preserve

/-!
# `std.sort.block.block` copies: cut states, `Common` and step lemmas shared by every copy

* the items as rows: `row E G e` (element `e` of the byte function `G`), `rows E G n`;
  `elems_of_slice`: a machine whose items hold `G` has `elems = rows`;
* `PreI c m`: the precondition the copies' assertions carry, `PreAt c imageC` with the callees'
  contracts `Ctx` (`Ctx.lean`) in its last conjunct;
* `Common c m mh`: what every cut after the prologue keeps: `sp` and `s0` as the prologue sets
  them, the saved registers in their frame slots, the `stack` bytes below the entry `sp` present,
  memory changed only in the items and the stack, the rodata of `imageC` loaded;
* cut states: `S0 c` (entry; region 0 the frame, region 1 the items, size unknown), `SC` (no
  region: `Rotate.SO`), `SW c r off` (an element-pair swap loop: one region of `E + 1` bytes whose
  first and last bytes are the two bytes being exchanged, register `r` = its base plus `off`),
  `SE c` (the epilogue: the frame with the saved registers as `known` words `var (32 + r)`);
* step lemmas: `entry_step` (the prologue's stores), `plain_step` (no store), `swap_step` (one
  byte of a pair swap: `revAt i 2 0 k` to `revAt i 2 0 (k+1)`), `call_common` (a callee that
  writes only below the frame), `epi_post` (the epilogue's return is `Post`);
* cut facts: `cut0_facts`, `cutW_facts`, `cutE_facts` (`Rotate.cutO_facts` for `SC`).
-/

namespace ZesuExec.Fn.SortBlock
open ZesuExec ZesuExec.Sym ZesuExec.Vc ZesuExec.Machine
open ZesuExec.Fn.Rotate (SliceIs revAt rev bytesOf slice_bytesOf elem_lt)
open ZesuExec.Fn.SortBlock.Rotate (keepsB keeps_of entryEnv_vars_lt find_slot memByte_slot)

/-! ## Rows -/

/-- Element `e` of the byte function `G` (`E` bytes). -/
def row (E : Nat) (G : Nat → Nat → Byte) (e : Nat) : List Byte := (List.range E).map (G e)

/-- The first `n` elements of `G`. -/
def rows (E : Nat) (G : Nat → Nat → Byte) (n : Nat) : List (List Byte) := (List.range n).map (row E G)

theorem elems_of_slice (c : Cfg) {p : Word} {n : Nat} {mh : Machine} {G : Nat → Nat → Byte}
    (h : SliceIs c.E n p mh G) : elems c mh p n = rows c.E G n := by
  unfold elems rows row elem
  refine List.map_congr_left fun e he => List.map_congr_left fun o ho => ?_
  rw [h e (List.mem_range.mp he) o (List.mem_range.mp ho)]; rfl

theorem rows_congr {E n : Nat} {G G' : Nat → Nat → Byte} (h : ∀ e < n, ∀ o < E, G e o = G' e o) :
    rows E G n = rows E G' n := by
  unfold rows row
  exact List.map_congr_left fun e he => List.map_congr_left fun o ho =>
    h e (List.mem_range.mp he) o (List.mem_range.mp ho)

/-! ## `Common` -/

section
variable (c : Cfg)

/-- What every cut after the prologue keeps (the scratch word stays present for `memcpy`). -/
def Common (m mh : Machine) : Prop :=
  RodataLoaded imageC mh ∧ mh.reg 2 = frame c m ∧ mh.reg 8 = m.reg 2 ∧
  (∀ s ∈ c.saved, ∀ t < 8, mh.mem (frame c m + w (s.1 + t)) =
    some (byteOf (m.reg (Fin.ofNat 32 s.2)) t)) ∧
  (∀ j < c.stack, (mh.mem (low c m + w j)).isSome) ∧
  SameOutside (Writes c m) m mh ∧ (∀ j < 8, (mh.mem (scratch + w j)).isSome)

/-- The items at entry. -/
def G0 (m : Machine) : Nat → Nat → Byte := bytesOf c.E (ptr m) m

/-- The precondition the copies' assertions carry: `PreAt c imageC` (the same conjuncts) with the
callees' contracts over `imageC` (`Ctx`) in the last conjunct, beside `KeysDistinct`. -/
def PreI (m : Machine) : Prop :=
  RodataLoaded imageC m ∧ StackOk m c.stack ∧ RetAligned m ∧ c.E * len m < 2 ^ 32 ∧
  Machine.writable (ptr m).toNat (c.E * len m) = true ∧
  (∀ j < c.E * len m, (m.mem (ptr m + w j)).isSome) ∧
  Disjoint (ptr m, c.E * len m) (low c m, c.stack) ∧ ScratchOk c m ∧
  ((c.keysDistinct = true → KeysDistinct c m) ∧ Ctx)

end

theorem PreI.ctx {c : Cfg} {m : Machine} (h : PreI c m) : Ctx := h.2.2.2.2.2.2.2.2.2

/-- `PreI` from `PreAt` over an image that contains `imageC`, and the callees' contracts. -/
theorem PreI.of_preAt {c : Cfg} {img : Image} {m : Machine} (hs : imageC.Sub img)
    (h : PreAt c img m) (hc : Ctx) : PreI c m :=
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ⟨h1.of_sub hs, h2, h3, h4, h5, h6, h7, h8, h9, hc⟩

/-! ## Facts from `PreI` -/

section
variable {c : Cfg} {m : Machine}

theorem pre_ram (h : PreI c m) : Layout.ramLo ≤ (ptr m).toNat ∧
    (ptr m).toNat + c.E * len m ≤ Layout.ramHi := by
  have := h.2.2.2.2.1
  simp [Machine.writable, Machine.inRange] at this; exact ⟨this.1, this.2⟩

theorem pre_hfit (h : PreI c m) : (ptr m).toNat + c.E * len m < 2 ^ 64 := by
  have := (pre_ram h).2; unfold Layout.ramHi at this; omega

theorem pre_stack (h : PreI c m) : (low c m).toNat = (m.reg 2).toNat - c.stack ∧
    (frame c m).toNat = (m.reg 2).toNat - c.fs ∧ Layout.ramLo + c.stack ≤ (m.reg 2).toNat ∧
    (m.reg 2).toNat ≤ Layout.ramHi ∧ (m.reg 2).toNat % 16 = 0 := by
  obtain ⟨-, ⟨hal, hlo, hhi, -⟩, -⟩ := h
  have := c.fs_le
  unfold low frame
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Layout.ramLo, Layout.ramHi] at hlo hhi ⊢
  have : (m.reg 2).toNat < 2 ^ 64 := (m.reg 2).isLt
  refine ⟨?_, ?_, ?_, ?_, hal⟩ <;> omega

theorem low_addr (h : PreI c m) {j : Nat} (hj : j < c.stack) :
    (low c m + w j).toNat = (low c m).toNat + j := by
  obtain ⟨hl, -, hlo, hhi, -⟩ := pre_stack h
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

theorem frame_addr (h : PreI c m) {j : Nat} (hj : j < c.fs) :
    (frame c m + w j).toNat = (frame c m).toNat + j := by
  obtain ⟨-, hf, hlo, hhi, -⟩ := pre_stack h
  have := c.fs_le
  exact toNat_add_ofNat (by unfold Layout.ramHi at hhi; omega)

/-- A frame byte as a stack byte. -/
theorem frame_eq_low (h : PreI c m) {j : Nat} (hj : j < c.fs) :
    frame c m + w j = low c m + w (c.stack - c.fs + j) := by
  have := c.fs_le
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  apply BitVec.eq_of_toNat_eq
  rw [frame_addr h hj, low_addr h (by omega)]; omega

theorem in_stack (h : PreI c m) {j : Nat} (hj : j < c.stack) : InRange (low c m) c.stack (low c m + w j) := by
  unfold InRange; rw [low_addr h hj]; omega

theorem item_addr (h : PreI c m) {e o : Nat} (he : e < len m) (ho : o < c.E) :
    (ptr m + w (c.E * e + o)).toNat = (ptr m).toNat + (c.E * e + o) := by
  have := elem_lt he ho
  exact toNat_add_ofNat (by have := pre_hfit h; omega)

theorem in_items (h : PreI c m) {e o : Nat} (he : e < len m) (ho : o < c.E) :
    InRange (ptr m) (c.E * len m) (ptr m + w (c.E * e + o)) := by
  have := elem_lt he ho
  unfold InRange; rw [item_addr h he ho]; omega

theorem items_not_stack (h : PreI c m) {a : Word} (ha : InRange (ptr m) (c.E * len m) a) :
    ¬ InRange (low c m) c.stack a := by
  have hd := h.2.2.2.2.2.2.1
  unfold Disjoint at hd; unfold InRange at *; simp only at hd; omega

theorem items_not_scratch (h : PreI c m) {a : Word} (ha : InRange (ptr m) (c.E * len m) a) :
    ¬ InRange scratch 8 a := by
  have hd := h.2.2.2.2.2.2.2.1.2.1
  unfold Disjoint at hd; unfold InRange at *; simp only at hd; omega

theorem stack_not_scratch (h : PreI c m) {a : Word} (ha : InRange (low c m) c.stack a) :
    ¬ InRange scratch 8 a := by
  have hd := h.2.2.2.2.2.2.2.1.2.2
  unfold Disjoint at hd; unfold InRange at *; simp only at hd; omega

theorem in_scratch {j : Nat} (hj : j < 8) : InRange scratch 8 (scratch + w j) := by
  unfold InRange scratch
  rw [toNat_add_ofNat (by simp [Layout.extraParams]; omega)]
  simp [Layout.extraParams]; omega

theorem rodata_not_writes (h : PreI c m) {a b : Nat} (hb : imageC.rodataByte? a = some b) :
    ¬ Writes c m (BitVec.ofNat 64 a) := by
  have := Image.RoRange.range hb
  have hr := (pre_ram h).1
  obtain ⟨hl, -, hlo, hhi, -⟩ := pre_stack h
  unfold Writes InRange Layout.rodataHi scratch at *; unfold Layout.ramLo Layout.extraParams at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega

end

/-! ## `Common` across steps -/

section
variable {c : Cfg} {m mh m' : Machine}

/-- A step that changes memory only in the items, `sp` and `s0` kept. -/
theorem common_items (h : PreI c m) (hc : Common c m mh)
    (hso : SameOutside (InRange (ptr m) (c.E * len m)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common c m m' := by
  obtain ⟨hro, h2', h8', hsv, hpres, hout, hsc⟩ := hc
  refine ⟨fun a b hb => ?_, h2.trans h2', h8.trans h8', fun s hs t ht => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj => ?_⟩
  · rw [hso _ (fun hi => rodata_not_writes h hb (.inl hi))]; exact hro a b hb
  · have hle := c.saved_le s hs
    rw [hso _ (fun hi => items_not_stack h hi (by
      rw [frame_eq_low h (by omega)]; exact in_stack h (by have := c.fs_le; omega)))]
    exact hsv s hs t ht
  · rw [hso _ (fun hi => items_not_stack h hi (in_stack h hj))]; exact hpres j hj
  · rw [hso _ (fun hi => ha (.inl hi))]; exact hout a ha
  · rw [hso _ (fun hi => items_not_scratch h hi (in_scratch hj))]
    exact hsc j hj

/-- A callee that changes memory only in `R` (inside the stack below the frame) and keeps every
present byte present, `sp` and `s0` kept. -/
theorem common_call (h : PreI c m) (hc : Common c m mh) {R : Word → Prop}
    (hR : ∀ a, R a → InRange (low c m) (c.stack - c.fs) a)
    (hso : SameOutside R mh m') (hpr : Preserved mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common c m m' := by
  obtain ⟨hro, h2', h8', hsv, hpres, hout, hsc⟩ := hc
  obtain ⟨hl, hf, hlo, hhi, -⟩ := pre_stack h
  have hfs := c.fs_le
  refine ⟨fun a b hb => ?_, h2.trans h2', h8.trans h8', fun s hs t ht => ?_, fun j hj => ?_,
    fun a ha => ?_, fun j hj => hpr.1 _ (hsc j hj)⟩
  · rw [hso _ (fun hr => rodata_not_writes h hb (.inr (.inl (by
      have := hR _ hr; unfold InRange at *; omega))))]
    exact hro a b hb
  · have hle := c.saved_le s hs
    rw [hso _ (fun hr => by
      have := hR _ hr
      unfold InRange at this
      rw [frame_addr h (by omega)] at this; omega)]
    exact hsv s hs t ht
  · exact hpr.1 _ (hpres j hj)
  · rw [hso _ (fun hr => ha (.inr (.inl (by have := hR _ hr; unfold InRange at *; omega))))]
    exact hout a ha

/-- A step that changes no memory, `sp` and `s0` kept. -/
theorem common_keep (h : PreI c m) (hc : Common c m mh) (hso : ∀ a, m'.mem a = mh.mem a)
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) : Common c m m' :=
  common_items h hc (fun a _ => hso a) h2 h8

end

/-! ## Cut states and environments -/

section
variable (c : Cfg)

def frameR : Region := ⟨some c.fs, 16, true⟩
/-- The items: `E · len` bytes, a size the run does not know. -/
def itemsR : Region := ⟨none, 1, true⟩
/-- An element pair being swapped: `E + 1` bytes from the first byte exchanged. -/
def pairR : Region := ⟨some (c.E + 1), 1, true⟩

def S0 : SState :=
  entryState (fun i => if i = 2 then some (.ptr 0 c.fs) else if i = 10 then some (.ptr 1 0) else none)
    [frameR c, itemsR] []
def SW (r off : Nat) : SState :=
  entryState (fun i => if i = r then some (.ptr 0 (off : Int)) else none) [pairR c] []
def knownE : List Write := c.saved.map fun s => ⟨0, s.1, 8, .var (32 + s.2)⟩
def SE : SState := entryState (fun i => if i = 2 then some (.ptr 0 0) else none) [frameR c] (knownE c)

def env0 (m : Machine) : Env := entryEnv m [(frame c m, c.fs), (ptr m, c.E * len m)]
def envW (r off : Nat) (mh : Machine) : Env :=
  entryEnv mh [(mh.reg (Fin.ofNat 32 r) - w off, c.E + 1)]
def envE (m mh : Machine) : Env :=
  (entryEnv mh [(frame c m, c.fs)]).setVars 32 fun k => m.reg (Fin.ofNat 32 k)

/-- The swap's two stores: the first byte gets the last and back. -/
def swapW : List Write := [⟨0, c.E, 1, .init 0 0 1⟩, ⟨0, 0, 1, .init 0 c.E 1⟩]

end

/-! ## Small lemmas -/

theorem ofInt_cancel (b : Word) (n : Nat) : b - w n + BitVec.ofInt 64 (n : Int) = b := by
  rw [BitVec.ofInt_natCast]; exact BitVec.sub_add_cancel b _

theorem add_w_add (p : Word) (a b : Nat) : p + w a + w b = p + w (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- A byte of a `SliceIs` is present. -/
theorem slice_some {E n : Nat} {p : Word} {mh : Machine} {G : Nat → Nat → Byte}
    (hs : SliceIs E n p mh G) {q : Nat} (hq : q < E * n) : (mh.mem (p + w q)).isSome := by
  have hE : 0 < E := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
  have hqe : q = E * (q / E) + q % E := (Nat.div_add_mod q E).symm
  have he : q / E < n := (Nat.div_lt_iff_lt_mul hE).mpr (by rw [Nat.mul_comm]; exact hq)
  rw [hqe, hs _ he _ (Nat.mod_lt _ hE)]; rfl

/-- A byte of a writable region of a state is present after a run matching a state with as many
regions. -/
theorem inW_some {env : Env} {S S' : SState} {m' : Machine} {a : Word} (hm : Match env S' m')
    (hlen : S'.regions.length = S.regions.length) (h : InWritable env S a) : (m'.mem a).isSome := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hr : r < S.regions.length := (List.getElem?_eq_some_iff.mp hR).1
  rw [hm.mem r j (by omega) hj]; rfl

/-- No write of `ws` is in region `r`. -/
theorem memByte_none {env : Env} {ws : List Write} {r : Nat} (h : ∀ x ∈ ws, x.r ≠ r) (j : Nat) :
    memByte env ws r j = env.byte0 r j := by
  unfold memByte
  rw [List.find?_eq_none.mpr fun x hx => by simp [Write.covers, h x hx]]

/-- The bytes after the swap's two stores. -/
theorem memByte_swapW (c : Cfg) (env : Env) (hE : 0 < c.E) (j : Nat) :
    memByte env (swapW c) 0 j =
      if j = c.E then env.byte0 0 0 else if j = 0 then env.byte0 0 c.E else env.byte0 0 j := by
  have hbyte : ∀ b : Byte, byteOf (ofBytesLE [b]) 0 = b := fun b =>
    byteOf_ofBytesLE [b] (by simp) 0 (by simp)
  unfold memByte swapW
  by_cases h1 : j = c.E
  · subst h1; simp [List.find?, Write.covers, Sym.eval, byteList, hbyte]
  · by_cases h0 : j = 0
    · subst h0
      have hE' : c.E ≠ 0 := by omega
      simp [List.find?, Write.covers, hE', Ne.symm hE', Sym.eval, byteList, hbyte]
    · have : (decide (c.E ≤ j) && decide (j < c.E + 1)) = false := by simp; omega
      simp [List.find?, Write.covers, h1, h0, this]

/-! ## The entry -/

section
variable {c : Cfg} {m m' : Machine} {lS : SState}

theorem inW_0 {a : Word} (h : InWritable (env0 c m) (S0 c) a) :
    (∃ j < c.fs, a = frame c m + w j) ∨ (∃ j < c.E * len m, a = ptr m + w j) := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hr : r < 2 := by
    rcases Nat.lt_or_ge r 2 with hc | hc
    · exact hc
    · simp [S0, entryState, List.getElem?_eq_none (show [frameR c, itemsR].length ≤ r by simp; omega)] at hR
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · left; exact ⟨j, by simpa [env0, entryEnv, Env.size] using hj, by simp [env0, entryEnv, Env.base]⟩
  · right; exact ⟨j, by simpa [env0, entryEnv, Env.size] using hj, by simp [env0, entryEnv, Env.base]⟩

theorem inW_0_writes' (h : PreI c m) {a : Word} (ha : InWritable (env0 c m) (S0 c) a) :
    InRange (ptr m) (c.E * len m) a ∨ InRange (low c m) c.stack a := by
  have := c.fs_le
  rcases inW_0 ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · right; rw [frame_eq_low h hj]; exact in_stack h (by omega)
  · left; unfold InRange; rw [toNat_add_ofNat (by have := pre_hfit h; omega)]; omega

theorem inW_0_writes (h : PreI c m) {a : Word} (ha : InWritable (env0 c m) (S0 c) a) : Writes c m a :=
  (inW_0_writes' h ha).elim .inl (fun h' => .inr (.inl h'))

/-- The entry run does not write the scratch word. -/
theorem inW_0_not_scratch (h : PreI c m) {a : Word} (ha : InWritable (env0 c m) (S0 c) a) :
    ¬ InRange scratch 8 a := by
  rcases inW_0_writes' h ha with h' | h'
  · exact items_not_scratch h h'
  · exact stack_not_scratch h h'

theorem entry_some (h : PreI c m) {j : Nat} (hj : j < c.stack) : (m.mem (low c m + w j)).isSome := by
  have := h.2.1.2.2.2 j hj; unfold low; exact this

/-- The entry run: the prologue stores the saved registers; the items are the entry's. -/
theorem entry_step (h : PreI c m) (hm : Match (env0 c m) lS m')
    (hso : SameOutside (InWritable (env0 c m) (S0 c)) m m')
    (hw : lS.mem = (c.saved.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write)).reverse)
    (hr : lS.regions.length = 2) (hsp : lS.reg 2 = .ptr 0 0) (hs0 : lS.reg 8 = .ptr 0 c.fs) :
    Common c m m' ∧ SliceIs c.E (len m) (ptr m) m' (G0 c m) := by
  have hfs := c.fs_le
  have hb0 : (env0 c m).base 0 = frame c m := by simp [env0, entryEnv, Env.base]
  have hb1 : (env0 c m).base 1 = ptr m := by simp [env0, entryEnv, Env.base]
  have hd : (c.saved.reverse).Pairwise (fun x y => x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) :=
    List.pairwise_reverse.mpr (c.saved_disj.imp fun h => h.symm)
  have hw' : lS.mem = c.saved.reverse.map fun s => (⟨0, s.1, 8, .var s.2⟩ : Write) := by
    rw [hw, List.map_reverse]
  refine ⟨⟨fun a b hb => ?_, ?_, ?_, fun s hs t ht => ?_, fun j hj => ?_, fun a ha => ?_,
    fun j hj => ?_⟩, ?_⟩
  · rw [hso _ (fun hw => rodata_not_writes h hb (inW_0_writes h hw))]; exact h.1 a b hb
  · rw [← hm.regs 2]; show Sym.eval _ (lS.reg 2) = _
    rw [hsp]; simp [Sym.eval, env0, entryEnv, Env.base]
  · rw [← hm.regs 8]; show Sym.eval _ (lS.reg 8) = _
    rw [hs0]
    simp only [Sym.eval_ptr, env0, entryEnv, Env.base, List.getD_cons_zero]
    exact ofInt_cancel _ _
  · have hle := c.saved_le s hs
    rw [← hb0, hm.mem 0 (s.1 + t) (by omega) (by simp [env0, entryEnv, Env.size]; omega), hw',
      memByte_slot _ _ _ hd (List.mem_reverse.mpr hs) ht]
    rfl
  · by_cases hw : InWritable (env0 c m) (S0 c) (low c m + w j)
    · exact inW_some hm (by simp [S0, entryState, hr]) hw
    · rw [hso _ hw]; exact entry_some h hj
  · exact hso a fun hw => ha (inW_0_writes h hw)
  · rw [hso _ fun hw => inW_0_not_scratch h hw (in_scratch hj)]; exact h.2.2.2.2.2.2.2.1.1 j hj
  · intro e he o ho
    have hq := elem_lt he ho
    rw [← hb1, hm.mem 1 (c.E * e + o) (by omega) (by simpa [env0, entryEnv, Env.size] using hq),
      memByte_none (fun x hx => by rw [hw'] at hx; simp at hx; obtain ⟨s, t, -, rfl⟩ := hx; simp)]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.2.2.2.2.2.1 _ hq)
    simp [Env.byte0, env0, entryEnv, G0, bytesOf, hb]

theorem cut0_facts (h : PreI c m) : Env.WF (env0 c m) (S0 c) ∧ Match (env0 c m) (S0 c) m := by
  have hfs := c.fs_le
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  have hram := pre_ram h
  have hd := h.2.2.2.2.2.2.1
  refine ⟨entry_wf (m := m) [((frame c m, c.fs), frameR c), ((ptr m, c.E * len m), itemsR)] ?_ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨by simp [frameR], ?_, ?_⟩
      · show (frame c m).toNat % 16 = 0
        have := c.fs_align; omega
      · show Machine.writable (frame c m).toNat c.fs = true
        simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega
    · refine ⟨by simp [itemsR], by simp [itemsR, Nat.mod_one], ?_⟩
      exact h.2.2.2.2.1
  · simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, Disjoint]
    refine ⟨?_, fun _ h => h.elim⟩
    unfold Disjoint at hd; simp only at hd ⊢; omega
  · refine entry_match (fun i hi s hs => ?_) (fun r j hr hj => ?_) (by simp)
    · by_cases h2 : i.val = 2
      · simp only [h2, if_true, Option.some.injEq] at hs
        subst hs
        have : i = 2 := Fin.ext h2
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        exact ofInt_cancel _ _
      · by_cases h10 : i.val = 10
        · simp only [h10, if_true, Option.some.injEq, show (10 : Nat) ≠ 2 by decide, if_false] at hs
          subst hs
          have : i = 10 := Fin.ext h10
          subst this
          simp [Sym.eval, entryEnv, Env.base, ptr]
        · simp [h2, h10] at hs
    · simp at hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have hj' : j < c.fs := by simpa [entryEnv, Env.size] using hj
        simp only [entryEnv, Env.base, List.getD_cons_zero]
        rw [frame_eq_low h hj']; exact entry_some h (by omega)
      · have hj' : j < c.E * len m := by simpa [entryEnv, Env.size] using hj
        simpa [entryEnv, Env.base] using h.2.2.2.2.2.1 j hj'

end

/-! ## Steps after the entry -/

section
variable {c : Cfg} {m mh m' : Machine} {lS : SState}

/-- A run with no region (`Rotate.SO`): memory unchanged. -/
theorem plain_step {G : Nat → Nat → Byte} (h : PreI c m) (hc : Common c m mh)
    (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hso : SameOutside (InWritable (Rotate.envO mh) Rotate.SO) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common c m m' ∧ SliceIs c.E (len m) (ptr m) m' G :=
  ⟨common_keep h hc (fun a => hso a Rotate.not_inW_O) h2 h8,
    hs.keep fun _ _ _ _ => hso _ Rotate.not_inW_O⟩

theorem inW_W {r off : Nat} {a : Word} (h : InWritable (envW c r off mh) (SW c r off) a) :
    ∃ j < c.E + 1, a = mh.reg (Fin.ofNat 32 r) - w off + w j := by
  obtain ⟨r', R, j, hR, -, hj, rfl⟩ := h
  have hr : r' = 0 := by
    rcases Nat.lt_or_ge r' 1 with hc | hc
    · omega
    · simp [SW, entryState, List.getElem?_eq_none (show [pairR c].length ≤ r' by simp; omega)] at hR
  subst hr
  exact ⟨j, by simpa [envW, entryEnv, Env.size] using hj, by simp [envW, entryEnv, Env.base]⟩

/-- One byte of the swap of elements `i` and `i + 1`: the items move from `revAt i 2 0 k` to
`revAt i 2 0 (k+1)`; `Common` holds. -/
theorem swap_step {r off i k : Nat} {G : Nat → Nat → Byte} (h : PreI c m) (hc : Common c m mh)
    (hi : i + 2 ≤ len m) (hk : k < c.E)
    (hs : SliceIs c.E (len m) (ptr m) mh (revAt i 2 0 k G))
    (hb : mh.reg (Fin.ofNat 32 r) - w off = ptr m + w (c.E * i + k))
    (hm : Match (envW c r off mh) lS m') (hr : lS.regions.length = 1) (hw : lS.mem = swapW c)
    (hso : SameOutside (InWritable (envW c r off mh) (SW c r off)) mh m')
    (h2 : m'.reg 2 = mh.reg 2) (h8 : m'.reg 8 = mh.reg 8) :
    Common c m m' ∧ SliceIs c.E (len m) (ptr m) m' (revAt i 2 0 (k + 1) G) := by
  have hfit := pre_hfit h
  have hEi : c.E * i + k + c.E < c.E * len m := by
    have := Nat.mul_le_mul_left c.E hi; rw [Nat.mul_add] at this; omega
  have hbase : (envW c r off mh).base 0 = ptr m + w (c.E * i + k) := by
    simp [envW, entryEnv, Env.base, hb]
  have hmem : ∀ j < c.E + 1, m'.mem (ptr m + w (c.E * i + k + j)) =
      some (memByte (envW c r off mh) lS.mem 0 j) := by
    intro j hj
    rw [← add_w_add, ← hbase]; exact hm.mem 0 j (by omega) (by simp [envW, entryEnv, Env.size]; omega)
  have hb0 : ∀ j < c.E + 1, (envW c r off mh).byte0 0 j = (mh.mem (ptr m + w (c.E * i + k + j))).getD 0 := by
    intro j hj; simp [Env.byte0, envW, entryEnv, hb, add_w_add]
  have hpres : ∀ j < c.E + 1, (mh.mem (ptr m + w (c.E * i + k + j))).isSome :=
    fun j hj => slice_some hs (by omega)
  have hgetD : ∀ j < c.E + 1, some ((mh.mem (ptr m + w (c.E * i + k + j))).getD 0) =
      mh.mem (ptr m + w (c.E * i + k + j)) := by
    intro j hj; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hpres j hj); simp [hb]
  have hE0 : 0 < c.E := by omega
  have hEe : c.E * (i + 1) + k = c.E * i + k + c.E := by rw [Nat.mul_add]; omega
  have w1 : m'.mem (ptr m + w (c.E * i + k)) = mh.mem (ptr m + w (c.E * (i + 1) + k)) := by
    have := hmem 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, hw, memByte_swapW c _ hE0, if_neg (by omega), if_pos rfl, hb0 c.E (by omega),
      hgetD c.E (by omega), hEe]
  have w2 : m'.mem (ptr m + w (c.E * (i + 1) + k)) = mh.mem (ptr m + w (c.E * i + k)) := by
    rw [hEe, hmem c.E (by omega), hw, memByte_swapW c _ hE0, if_pos rfl, hb0 0 (by omega),
      hgetD 0 (by omega), Nat.add_zero]
  have rest : ∀ a, a ≠ ptr m + w (c.E * i + k) → a ≠ ptr m + w (c.E * (i + 1) + k) →
      m'.mem a = mh.mem a := by
    intro a h1 h2
    by_cases hwr : InWritable (envW c r off mh) (SW c r off) a
    · obtain ⟨j, hj, rfl⟩ := inW_W hwr
      rw [hb, add_w_add] at h1 h2 ⊢
      have hj0 : j ≠ 0 := fun e => h1 (by rw [e, Nat.add_zero])
      have hjE : j ≠ c.E := fun e => h2 (by rw [e, hEe])
      rw [hmem j hj, hw, memByte_swapW c _ hE0, if_neg hjE, if_neg hj0, hb0 j hj, hgetD j hj]
    · exact hso a hwr
  refine ⟨common_items h hc (fun a ha => hso a fun hwr => ha ?_) h2 h8, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := inW_W hwr
    rw [hb, add_w_add]; unfold InRange; rw [toNat_add_ofNat (by omega)]; omega
  · have := Rotate.slice_revAt_succ (lo := i) (L := 2) (i := 0) hfit hs hi (by omega) hk
      (by simpa using w1) (by simpa using w2) (by simpa using rest)
    exact this

end

/-! ## Swap cuts and the epilogue -/

section
variable {c : Cfg} {m mh m' : Machine} {lS : SState}

theorem cutW_facts {r off i k : Nat} {G : Nat → Nat → Byte} (h : PreI c m) (hr32 : r < 32)
    (hi : i + 2 ≤ len m) (hk : k < c.E) (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hb : mh.reg (Fin.ofNat 32 r) - w off = ptr m + w (c.E * i + k)) :
    Env.WF (envW c r off mh) (SW c r off) ∧ Match (envW c r off mh) (SW c r off) mh := by
  have hfit := pre_hfit h
  have hram := pre_ram h
  have hEi : c.E * i + k + c.E < c.E * len m := by
    have := Nat.mul_le_mul_left c.E hi; rw [Nat.mul_add] at this; omega
  have hbn : (ptr m + w (c.E * i + k)).toNat = (ptr m).toNat + (c.E * i + k) :=
    toNat_add_ofNat (by omega)
  refine ⟨entry_wf (m := mh) [((mh.reg (Fin.ofNat 32 r) - w off, c.E + 1), pairR c)] ?_ (by simp), ?_⟩
  · simp only [List.mem_singleton]
    rintro p rfl
    refine ⟨by simp [pairR], by simp [pairR, Nat.mod_one], ?_⟩
    simp only [pairR, if_true]
    rw [hb]; simp only [Machine.writable, Machine.inRange, hbn, Bool.and_eq_true, decide_eq_true_eq]
    unfold Layout.ramLo Layout.ramHi at *; omega
  · refine entry_match (fun i' _ s hs => ?_) (fun r' j hr' hj => ?_) (by simp)
    · by_cases e : i'.val = r
      · simp only [e, if_true, Option.some.injEq] at hs; subst hs
        have : i' = Fin.ofNat 32 r := by apply Fin.ext; simp [Fin.ofNat]; omega
        subst this
        simp only [Sym.eval_ptr, entryEnv, Env.base, List.getD_cons_zero]
        exact ofInt_cancel _ _
      · simp [e] at hs
    · have hr' : r' = 0 := by simp at hr'; omega
      subst hr'
      have hj' : j < c.E + 1 := by simpa [entryEnv, Env.size] using hj
      simp only [entryEnv, Env.base, List.getD_cons_zero]
      rw [hb, add_w_add]; exact slice_some hs (by omega)

theorem envE_vars (c : Cfg) (m mh : Machine) :
    ∀ i < 32, (envE c m mh).vars i = mh.reg (Fin.ofNat 32 i) := by
  intro i hi; simp [envE, Env.setVars, show ¬ 32 ≤ i by omega, entryEnv]

theorem cutE_facts (h : PreI c m) (hc : Common c m mh) :
    Env.WF (envE c m mh) (SE c) ∧ Match (envE c m mh) (SE c) mh := by
  have hfs := c.fs_le
  obtain ⟨hl, hf, hlo, hhi, hal⟩ := pre_stack h
  obtain ⟨-, h2, -, hsv, hpres, -, -⟩ := hc
  have hwf := entry_wf (m := mh) (ov := fun i => if i = 2 then some (.ptr 0 0) else none)
    (ks := knownE c) [((frame c m, c.fs), frameR c)] (by
      simp only [List.mem_singleton]
      rintro p rfl
      refine ⟨by simp [frameR], ?_, ?_⟩
      · show (frame c m).toNat % 16 = 0
        have := c.fs_align; omega
      · show Machine.writable (frame c m).toNat c.fs = true
        simp [Machine.writable, Machine.inRange]; unfold Layout.ramLo Layout.ramHi at *; omega)
    (by simp)
  refine ⟨⟨hwf.len, hwf.disjoint, hwf.size, hwf.align, hwf.range⟩, ⟨by simp [SE, entryState],
    fun i => ?_, fun r j hr hj => ?_, fun k hk t ht => ?_⟩⟩
  · rw [show (SE c).reg i.val = if i.val = 0 then .lit 0 else
        ((fun i => if i = 2 then some (Sym.ptr 0 0) else none) i.val).getD (.var i.val) from
      entryState_reg _ _ _ i]
    by_cases h0 : i.val = 0
    · simp [h0, Sym.eval, Machine.reg]
    · by_cases e2 : i.val = 2
      · have : i = 2 := Fin.ext e2
        subst this
        simp [Sym.eval, envE, Env.setVars, entryEnv, Env.base, h2]
      · simp only [h0, e2, if_false, Option.getD_none, Sym.eval_var]
        rw [envE_vars c m mh _ i.isLt]
        simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  · simp [SE, entryState] at hr; subst hr
    have hj' : j < c.fs := by simpa [envE, Env.setVars, entryEnv, Env.size] using hj
    have := hpres (c.stack - c.fs + j) (by omega)
    rw [← frame_eq_low h hj'] at this
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
    simp [envE, Env.setVars, entryEnv, Env.base, memByte, SE, entryState, Env.byte0, hb]
  · simp only [SE, entryState, knownE, List.mem_map] at hk
    obtain ⟨s, hs, rfl⟩ := hk
    have := hsv s hs t ht
    have hr := c.saved_reg s hs
    simp [envE, Env.setVars, entryEnv, Env.byte0, Sym.eval, this]

theorem inW_E {a : Word} (h : InWritable (envE c m mh) (SE c) a) : ∃ j < c.fs, a = frame c m + w j := by
  obtain ⟨r, R, j, hR, -, hj, rfl⟩ := h
  have hr : r = 0 := by
    rcases Nat.lt_or_ge r 1 with hc | hc
    · omega
    · simp [SE, entryState, List.getElem?_eq_none (show [frameR c].length ≤ r by simp; omega)] at hR
  subst hr
  exact ⟨j, by simpa [envE, Env.setVars, entryEnv, Env.size] using hj,
    by simp [envE, Env.setVars, entryEnv, Env.base]⟩

/-- The epilogue's leaf restores `sp` and every callee-saved register from its slot. -/
def retRegsB (c : Cfg) (lS : SState) : Bool :=
  lS.reg 2 == .ptr 0 c.fs && calleeSaved.all fun i =>
    i.val == 2 || (c.saved.any (·.2 == i.val) && lS.reg i.val == .var (32 + i.val))

/-- The epilogue's return is `Post`, the items a sorted permutation of the entry's. -/
theorem epi_post {G : Nat → Nat → Byte} (h : PreI c m) (hc : Common c m mh)
    (hs : SliceIs c.E (len m) (ptr m) mh G)
    (hsp : SortedPerm c.key (rows c.E (G0 c m) (len m)) (rows c.E G (len m)))
    (hm : Match (envE c m mh) lS m')
    (hso : SameOutside (InWritable (envE c m mh) (SE c)) mh m')
    (hpc : m'.pc = (Sym.bin .and (.var 33) (.lit 18446744073709551614)).eval (envE c m mh))
    (hregs : retRegsB c lS = true) : Post c m m' := by
  obtain ⟨-, h2, -, -, -, hout, -⟩ := hc
  have hfs := c.fs_le
  have hv : ∀ i, 32 ≤ i → (envE c m mh).vars i = m.reg (Fin.ofNat 32 (i - 32)) := by
    intro i hi; simp [envE, Env.setVars, hi]
  simp only [retRegsB, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨hsp', hcs⟩ := hregs
  have hst : ∀ a, InWritable (envE c m mh) (SE c) a → InRange (low c m) c.stack a := fun a hw => by
    obtain ⟨j, hj, rfl⟩ := inW_E hw
    rw [frame_eq_low h hj]; exact in_stack h (by omega)
  have hs' : SliceIs c.E (len m) (ptr m) m' G := hs.keep fun e he o ho =>
    hso _ fun hw => items_not_stack h (in_items h he ho) (hst _ hw)
  refine ⟨⟨?_, fun i hi => ?_⟩, fun a ha => ?_, ?_⟩
  · rw [hpc]; simp only [Sym.eval_bin, Sym.eval_var, Sym.eval_lit, BinOp.eval]
    rw [hv 33 (by omega)]; rfl
  · have := List.all_eq_true.mp hcs i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
    rw [← hm.regs i]
    have e : Fin.ofNat 32 i.val = i := Fin.ext (by simp [Fin.ofNat])
    rcases this with h2' | ⟨-, he⟩
    · have : i = 2 := Fin.ext h2'
      subst this
      show Sym.eval _ (lS.reg 2) = _
      rw [hsp']
      simp only [Sym.eval_ptr, envE, Env.setVars, entryEnv, Env.base, List.getD_cons_zero]
      unfold frame; exact ofInt_cancel _ _
    · rw [he, Sym.eval_var, hv _ (by omega), show 32 + i.val - 32 = i.val by omega, e]
  · rw [hso a fun hw => ha (.inr (.inl (hst a hw)))]; exact hout a ha
  · rw [elems_of_slice c (slice_bytesOf h.2.2.2.2.2.1), elems_of_slice c hs']
    exact hsp

end

end ZesuExec.Fn.SortBlock
