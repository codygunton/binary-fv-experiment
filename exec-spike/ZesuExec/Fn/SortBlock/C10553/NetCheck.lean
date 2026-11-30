import ZesuExec.Fn.SortBlock.C10553.NetForms
import ZesuExec.Image.Names

/-!
# `sort.block.block__anon_10553`: a reflective checker for the network cuts' registers and slots

A leaf of the network loop runs from a cut assertion `netF … rs ss` (registers `rs`, frame slots
`ss`, both lists of `(register or offset, NT)`) to a leaf state `lS`; the target cut's registers
and frame slots must hold on the end machine `m'`. Every `NT` is a linear form over the loop's
atoms (`At`: `ptr`, `decimal`, `len`, `R`, `S`, `D`, `numerator`, the no-carry flag, `ord p`)
with coefficients mod `2^64` (`Lin`, `NT.lin`); `Lin.norm` sorts and merges the terms, so equal
normal forms mean equal words (`Lin.eval_of_norm`).

`trSym` reads a leaf's symbolic word as a `Lin`: source registers (`.var i`) and frame slots
(`.init fr off 8`) through the source form's lists, `add`, `sub`, `mul` and `sll` by constants,
the `sltu` of `numerator + R` against `D` (the flag) and its `xor 1` (the carry). `chkRegs` and
`chkSlots` compare the target form's lists with the leaf's registers and newest frame writes
(`slotR`; a slot no write touches keeps the source slot's value). `regs_of_chk`/`slots_of_chk`
turn a `decide`d check into `RegsAre`/`SlotsAre` on `m'`. The target's order is `sg … j'`, the
source's `sg … j`; `sub` maps target positions to source positions (`hsub`) and `red` names
positions whose source order is a known number (`hred`).
-/

namespace ZesuExec.Fn.SortBlock.C10553
open ZesuExec ZesuExec.Sym ZesuExec.Vc
open ZesuExec.Fn.MergeInPlace (FrameU64 SlotsAre byteList_shift)
open ZesuExec.Fn.Rotate (RegsAre)

/-! ## Atoms and linear forms -/

/-- The loop's atoms: `ptr`, `decimal`, `len`, `R`, `S`, `D`, `numerator`, the no-carry flag,
the order at position `p`. -/
inductive At
  | ptr | dc | ln | dR | dS | dD | nm | flag
  | ord (p : Nat)
  deriving DecidableEq, Repr

/-- The sort key of an atom (`Lin.norm`). -/
def At.key : At → Nat
  | .ptr => 0 | .dc => 1 | .ln => 2 | .dR => 3 | .dS => 4 | .dD => 5 | .nm => 6 | .flag => 7
  | .ord p => p + 8

theorem At.key_inj : ∀ {a b : At}, a.key = b.key → a = b := by
  intro a b h; cases a <;> cases b <;> simp_all [At.key]

/-- An atom's word at range `k`, `D`, network of `n`, after `j` swaps. -/
def At.val (m : Machine) (k D n j : Nat) : At → Word
  | .ptr => ZesuExec.Fn.SortBlock.ptr m
  | .dc => w (dec m D k)
  | .ln => w (len m)
  | .dR => w (sR m D)
  | .dS => w (sS m D)
  | .dD => w D
  | .nm => w (num m D k)
  | .flag => w (if nc m D k then 1 else 0)
  | .ord p => w (sg m D k n j p)

abbrev M64 : Nat := 2 ^ 64

/-- `c + Σ q·a` mod `2^64`. -/
structure Lin where
  c : Nat
  ts : List (At × Nat)
  deriving DecidableEq, Repr

namespace Lin

def evalTs (ρ : At → Word) : List (At × Nat) → Word
  | [] => 0
  | (a, q) :: l => w q * ρ a + evalTs ρ l

def eval (ρ : At → Word) (f : Lin) : Word := w f.c + evalTs ρ f.ts

def const (v : Nat) : Lin := ⟨v, []⟩
def atom (a : At) : Lin := ⟨0, [(a, 1)]⟩
def add (f g : Lin) : Lin := ⟨f.c + g.c, f.ts ++ g.ts⟩
def scale (q : Nat) (f : Lin) : Lin := ⟨q * f.c % M64, f.ts.map fun p => (p.1, q * p.2 % M64)⟩
def sub (f g : Lin) : Lin := f.add (g.scale (M64 - 1))

/-- Add `q·a` to a sorted term list without zero coefficients. -/
def ins (a : At) (q : Nat) : List (At × Nat) → List (At × Nat)
  | [] => if q % M64 = 0 then [] else [(a, q % M64)]
  | (b, r) :: l =>
    if a.key < b.key then (if q % M64 = 0 then (b, r) :: l else (a, q % M64) :: (b, r) :: l)
    else if a.key = b.key then (if (q + r) % M64 = 0 then l else (b, (q + r) % M64) :: l)
    else (b, r) :: ins a q l

def normTs : List (At × Nat) → List (At × Nat)
  | [] => []
  | (a, q) :: l => ins a q (normTs l)

/-- Terms sorted by `At.key`, merged, coefficients and constant reduced mod `2^64`. -/
def norm (f : Lin) : Lin := ⟨f.c % M64, normTs f.ts⟩

theorem w_mod (x : Nat) : w (x % M64) = w x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem w_zero_of {x : Nat} (h : x % M64 = 0) : w x = 0 := by
  rw [← w_mod, h]; rfl

theorem w_neg1 : w (M64 - 1) = -1 := by decide

theorem eval_ins (ρ : At → Word) (a : At) (q : Nat) :
    ∀ l, evalTs ρ (ins a q l) = w q * ρ a + evalTs ρ l
  | [] => by
    unfold ins
    split
    · next h => simp [evalTs, w_zero_of h]
    · simp [evalTs, w_mod]
  | (b, r) :: l => by
    unfold ins
    split
    · split
      · next h => simp [evalTs, w_zero_of h]
      · simp [evalTs, w_mod]
    · split
      · next hk =>
        have hab := At.key_inj hk; subst hab
        split
        · next h =>
          have h0 := w_zero_of h
          simp only [BitVec.ofNat_add] at h0
          simp only [evalTs]
          grind
        · simp only [evalTs, w_mod, BitVec.ofNat_add]; grind
      · simp only [evalTs, eval_ins ρ a q l]; grind

theorem eval_normTs (ρ : At → Word) : ∀ l, evalTs ρ (normTs l) = evalTs ρ l
  | [] => rfl
  | (a, q) :: l => by simp only [normTs, eval_ins, eval_normTs ρ l, evalTs]

theorem norm_eval (ρ : At → Word) (f : Lin) : f.norm.eval ρ = f.eval ρ := by
  simp only [norm, eval, w_mod, eval_normTs]

/-- Equal normal forms, equal words. -/
theorem eval_of_norm {ρ : At → Word} {f g : Lin} (h : f.norm = g.norm) : f.eval ρ = g.eval ρ := by
  rw [← norm_eval ρ f, h, norm_eval]

theorem evalTs_append (ρ : At → Word) : ∀ l l', evalTs ρ (l ++ l') = evalTs ρ l + evalTs ρ l'
  | [], _ => by simp [evalTs]
  | (a, q) :: l, l' => by simp only [List.cons_append, evalTs, evalTs_append ρ l l']; grind

theorem evalTs_scale (ρ : At → Word) (q : Nat) :
    ∀ l, evalTs ρ (l.map fun p => (p.1, q * p.2 % M64)) = w q * evalTs ρ l
  | [] => by simp [evalTs]
  | (a, r) :: l => by
    simp only [List.map_cons, evalTs, evalTs_scale ρ q l, w_mod, BitVec.ofNat_mul]; grind

theorem eval_const (ρ : At → Word) (v : Nat) : (const v).eval ρ = w v := by
  simp [const, eval, evalTs]

theorem eval_atom (ρ : At → Word) (a : At) : (atom a).eval ρ = ρ a := by
  simp [atom, eval, evalTs]

theorem eval_add (ρ : At → Word) (f g : Lin) : (f.add g).eval ρ = f.eval ρ + g.eval ρ := by
  simp only [add, eval, evalTs_append, BitVec.ofNat_add]; grind

theorem eval_scale (ρ : At → Word) (q : Nat) (f : Lin) : (f.scale q).eval ρ = w q * f.eval ρ := by
  simp only [scale, eval, evalTs_scale, w_mod, BitVec.ofNat_mul]; grind

theorem eval_sub (ρ : At → Word) (f g : Lin) : (f.sub g).eval ρ = f.eval ρ - g.eval ρ := by
  simp only [sub, eval_add, eval_scale, w_neg1]; grind

theorem eval_nil (ρ : At → Word) {f : Lin} (h : f.ts.isEmpty = true) : f.eval ρ = w f.c := by
  cases f with
  | mk c ts => cases ts with
    | nil => simp [eval, evalTs]
    | cons _ _ => simp at h

end Lin

/-! ## The loop's values as linear forms -/

/-- `NT` as a `Lin`: position `p` of the order is read at `sub p`, a known order `red` as its
number. -/
def NT.lin (sub : Nat → Nat) (red : Nat → Option Nat) : NT → Lin
  | .c v => .const v
  | .ln => .atom .ln
  | .dD => .atom .dD
  | .dS => .atom .dS
  | .dR => .atom .dR
  | .dc => .atom .dc
  | .nm => .atom .nm
  | .numR => (Lin.atom .nm).add (.atom .dR)
  | .flag => .atom .flag
  | .carry => (Lin.const 1).sub (.atom .flag)
  | .d104 => (Lin.atom .dc).scale 104
  | .ptrc off => (Lin.atom .ptr).add (.const off)
  | .item i off => ⟨104 * i + off, [(.ptr, 1), (.dc, 104)]⟩
  | .ord p => match red (sub p) with
    | some v => .const v
    | none => .atom (.ord (sub p))
  | .tbl => ⟨sym% B10553.jt0 + 0x0 + 8 - 32, [(.dS, 8), (.flag, M64 - 8)]⟩

theorem four_le_sS {m : Machine} {k D : Nat} (hl : LoopOk m k D) : 4 ≤ sS m D :=
  (Nat.le_div_iff_mul_le hl.1).2 (by have := hl.2.1; omega)

theorem NT.lin_eval {m : Machine} {k D n j j' : Nat} {sub : Nat → Nat} {red : Nat → Option Nat}
    (hsub : ∀ p, sg m D k n j' p = sg m D k n j (sub p))
    (hred : ∀ p v, red p = some v → sg m D k n j p = v) (hl : LoopOk m k D) (t : NT) :
    (NT.lin sub red t).eval (At.val m k D n j) = NT.eval m k D n j' t := by
  cases t with
  | c v => simp [NT.lin, Lin.eval_const, NT.eval]
  | ln => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | dD => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | dS => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | dR => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | dc => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | nm => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | flag => simp [NT.lin, Lin.eval_atom, NT.eval, At.val]
  | numR => simp [NT.lin, Lin.eval_add, Lin.eval_atom, NT.eval, At.val, BitVec.ofNat_add]
  | carry =>
    simp only [NT.lin, Lin.eval_sub, Lin.eval_const, Lin.eval_atom, NT.eval, At.val]
    split <;> decide
  | d104 =>
    simp only [NT.lin, Lin.eval_scale, Lin.eval_atom, NT.eval, At.val, BitVec.ofNat_mul]
  | ptrc off =>
    simp only [NT.lin, Lin.eval_add, Lin.eval_atom, Lin.eval_const, NT.eval, At.val]
  | item i off =>
    simp only [NT.lin, Lin.eval, Lin.evalTs, NT.eval, At.val, cfgE, Nat.mul_add,
      BitVec.ofNat_add, BitVec.ofNat_mul]
    grind
  | ord p =>
    simp only [NT.lin, NT.eval, hsub]
    split
    · next v h => rw [Lin.eval_const, hred _ _ h]
    · rw [Lin.eval_atom]; rfl
  | tbl =>
    have hS := four_le_sS hl
    simp only [NT.lin, Lin.eval, Lin.evalTs, NT.eval, At.val]
    split
    · rw [show sym% B10553.jt0 + 0x0 + 8 * (sS m D + 0 - 4) = sym% B9057.jt0 + 0x8 + 8 * sS m D by omega]
      simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
      have h8 : w (M64 - 8) = -8 := by decide
      rw [h8]; grind
    · rw [show sym% B10553.jt0 + 0x0 + 8 * (sS m D + 1 - 4) = sym% B9057.jt0 + 0x10 + 8 * sS m D by omega]
      simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
      grind

/-! ## The leaf's symbolic words as linear forms -/

/-- The `NT` of register or slot `i` in a form's list. -/
def lk : List (Nat × NT) → Nat → Option NT
  | [], _ => none
  | (a, t) :: l, i => if a = i then some t else lk l i

theorem lk_mem : ∀ {l : List (Nat × NT)} {i : Nat} {t : NT}, lk l i = some t → (i, t) ∈ l
  | [], _, _, h => by simp [lk] at h
  | (a, t') :: l, i, t, h => by
    unfold lk at h
    split at h
    · next ha => cases h; subst ha; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lk_mem h)

/-- The normal form of `numerator + R`. -/
def nfNR : Lin := ((Lin.atom .nm).add (.atom .dR)).norm
def nfD : Lin := (Lin.atom .dD).norm
def nfFlag : Lin := (Lin.atom .flag).norm
def nfOne : Lin := (Lin.const 1).norm

/-- One operation on two translated operands. -/
def binLin (op : BinOp) (fa fb : Lin) : Option Lin :=
  match op with
  | .add => some (fa.add fb)
  | .sub => some (fa.sub fb)
  | .mul =>
    if fa.norm.ts.isEmpty then some (fb.scale fa.norm.c)
    else if fb.norm.ts.isEmpty then some (fa.scale fb.norm.c) else none
  | .sll => if fb.norm.ts.isEmpty && decide (fb.norm.c < 64) then some (fa.scale (2 ^ fb.norm.c))
    else none
  | .sltu => if decide (fa.norm = nfNR) && decide (fb.norm = nfD) then some (.atom .flag) else none
  | .xor => if decide (fa.norm = nfFlag) && decide (fb.norm = nfOne) then
      some ((Lin.const 1).sub (.atom .flag)) else none
  | _ => none

/-- A leaf's symbolic word as a `Lin`, its unknowns the source registers `regs` (`.var i`) and
frame slots `slots` (`.init fr off 8`). -/
def trSym (fr : Nat) (regs slots : List (Nat × NT)) (red : Nat → Option Nat) : Sym → Option Lin
  | .lit n => some (.const n)
  | .var i => if i < 32 then (lk regs i).map (NT.lin id red) else none
  | .init r off n => if r = fr && n = 8 then (lk slots off).map (NT.lin id red) else none
  | .bin op a b =>
    match trSym fr regs slots red a, trSym fr regs slots red b with
    | some fa, some fb => binLin op fa fb
    | _, _ => none
  | _ => none

theorem binLin_eval {m : Machine} {k D n j : Nat} (hl : LoopOk m k D) (hlen : len m < 2 ^ 26)
    {op : BinOp} {fa fb f : Lin} (h : binLin op fa fb = some f) :
    op.eval (fa.eval (At.val m k D n j)) (fb.eval (At.val m k D n j)) = f.eval (At.val m k D n j) := by
  have hnil : ∀ {g : Lin}, g.norm.ts.isEmpty = true → g.eval (At.val m k D n j) = w g.norm.c :=
    fun hg => by rw [← Lin.norm_eval, Lin.eval_nil _ hg]
  cases op <;> simp only [binLin, Option.some.injEq, reduceCtorEq] at h
  · subst h; simp [BinOp.eval, Lin.eval_add]
  · subst h; simp [BinOp.eval, Lin.eval_sub]
  · -- `xor`: the flag against 1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next hxy =>
      cases h
      rw [Lin.eval_of_norm (g := Lin.atom .flag) hxy.1, Lin.eval_of_norm (g := Lin.const 1) hxy.2]
      simp only [Lin.eval_sub, Lin.eval_atom, Lin.eval_const, At.val, BinOp.eval]
      split <;> decide
    · cases h
  · -- `sll` by a constant below 64
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next hc =>
      cases h
      rw [hnil hc.1, Lin.eval_scale]
      simp only [BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fb.norm.c < 2 ^ 64 by
        have := hc.2; omega), Nat.mod_eq_of_lt hc.2, BitVec.shiftLeft_eq_mul_twoPow]
      rw [BitVec.mul_comm]
      congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
    · cases h
  · -- `sltu`: `numerator + R < D`
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next hxy =>
      cases h
      rw [Lin.eval_of_norm (g := (Lin.atom .nm).add (.atom .dR)) hxy.1,
        Lin.eval_of_norm (g := Lin.atom .dD) hxy.2]
      simp only [Lin.eval_add, Lin.eval_atom, At.val, BinOp.eval]
      have hn : num m D k < D := numAt_lt hl.1 k
      have hr : sR m D < D := Nat.mod_lt _ hl.1
      have hD : D < 2 ^ 26 := by have := hl.2.1; omega
      have hult : (w (num m D k) + w (sR m D)).ult (w D) = decide (num m D k + sR m D < D) := by
        simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := num m D k) (by omega), Nat.mod_eq_of_lt (a := sR m D) (by omega),
          Nat.mod_eq_of_lt (a := num m D k + sR m D) (by omega), Nat.mod_eq_of_lt (a := D) (by omega)]
      rw [hult]
      by_cases hc : num m D k + sR m D < D <;> simp [nc, hc]
    · cases h
  · -- `mul` with a constant side
    split at h
    · next hc => cases h; rw [hnil hc, Lin.eval_scale]; rfl
    · split at h
      · next hc => cases h; rw [hnil hc, Lin.eval_scale, BinOp.eval, BitVec.mul_comm]
      · cases h

theorem trSym_eval {fr : Nat} {regs slots : List (Nat × NT)} {red : Nat → Option Nat}
    {env : Env} {m : Machine} {k D n j : Nat}
    (hregs : ∀ i t, i < 32 → (i, t) ∈ regs → env.vars i = NT.eval m k D n j t)
    (hslots : ∀ off t, (off, t) ∈ slots → (Sym.init fr off 8).eval env = NT.eval m k D n j t)
    (hred : ∀ p v, red p = some v → sg m D k n j p = v) (hl : LoopOk m k D)
    (hlen : len m < 2 ^ 26) :
    ∀ {s : Sym} {f : Lin}, trSym fr regs slots red s = some f →
      s.eval env = f.eval (At.val m k D n j) := by
  intro s
  induction s with
  | lit n =>
    intro f h; simp only [trSym, Option.some.injEq] at h; subst h; rw [Lin.eval_const]; rfl
  | var i =>
    intro f h
    simp only [trSym] at h
    split at h
    · next hi =>
      cases ht : lk regs i with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h; cases h
        rw [NT.lin_eval (sub := id) (fun _ => rfl) hred hl, Sym.eval_var, hregs i t hi (lk_mem ht)]
    · cases h
  | init r off nb =>
    intro f h
    simp only [trSym, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      cases ht : lk slots off with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h; cases h
        rw [NT.lin_eval (sub := id) (fun _ => rfl) hred hl, hslots off t (lk_mem ht)]
    · cases h
  | bin op a b iha ihb =>
    intro f h
    simp only [trSym] at h
    split at h
    · next fa fb ha hb => rw [Sym.eval_bin, iha ha, ihb hb]; exact binLin_eval hl hlen h
    · cases h
  | _ => intro f h; simp [trSym] at h

/-! ## Registers -/

/-- Each target register `(r, t)`: `r < 32` and the leaf's register `r` reads as `t`. -/
def chkRegs (fr : Nat) (lS : SState) (regs slots : List (Nat × NT)) (sub : Nat → Nat)
    (red : Nat → Option Nat) : List (Nat × NT) → Bool
  | [] => true
  | (r, t) :: tgt =>
    (decide (r < 32) && match trSym fr regs slots red (lS.reg r) with
      | some f => decide (f.norm = (NT.lin sub red t).norm)
      | none => false) && chkRegs fr lS regs slots sub red tgt

/-- A slot load of the frame region `fr`, its initial bytes those of `mh` at `f`. -/
theorem init_frame {env : Env} {fr off : Nat} {mh : Machine} {f v : Word}
    (hb : ∀ x, env.byte0 fr x = (mh.mem (f + w x)).getD 0) (hv : FrameU64 mh f off v) :
    (Sym.init fr off 8).eval env = v := by
  simp only [Sym.eval]
  rw [← ofBytesLE_bytes8 v]
  congr 1
  apply byteList_shift
  intro t ht
  simp only [hb, Nat.zero_add, hv t ht, Option.getD_some]

theorem regs_of_chk {fr : Nat} {lS : SState} {regs slots tgt : List (Nat × NT)}
    {sub : Nat → Nat} {red : Nat → Option Nat} {env : Env} {m mh m' : Machine} {k D n j j' : Nat}
    (hm : Match env lS m') (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh (regs.map fun p => (p.1, p.2.eval m k D n j)))
    (hs : SlotsAre mh (frame cfg m) (slots.map fun p => (p.1, p.2.eval m k D n j)))
    (hb : ∀ x, env.byte0 fr x = (mh.mem (frame cfg m + w x)).getD 0)
    (hsub : ∀ p, sg m D k n j' p = sg m D k n j (sub p))
    (hred : ∀ p v, red p = some v → sg m D k n j p = v)
    (hl : LoopOk m k D) (hlen : len m < 2 ^ 26)
    (hc : chkRegs fr lS regs slots sub red tgt = true) :
    RegsAre m' (tgt.map fun p => (p.1, p.2.eval m k D n j')) := by
  have hregs : ∀ i t, i < 32 → (i, t) ∈ regs → env.vars i = NT.eval m k D n j t :=
    fun i t hi ht => (hv i hi).trans (hr.get (List.mem_map.2 ⟨(i, t), ht, rfl⟩))
  have hslots : ∀ off t, (off, t) ∈ slots → (Sym.init fr off 8).eval env = NT.eval m k D n j t :=
    fun off t ht => init_frame hb (hs.get (List.mem_map.2 ⟨(off, t), ht, rfl⟩))
  induction tgt with
  | nil => trivial
  | cons p tgt ih =>
    obtain ⟨r, t⟩ := p
    simp only [chkRegs, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hr32, hf⟩, hc⟩ := hc
    refine ⟨?_, ih hc⟩
    split at hf
    · next f htr =>
      rw [ZesuExec.Fn.Rotate.reg_at hm r hr32, trSym_eval hregs hslots hred hl hlen htr,
        Lin.eval_of_norm (of_decide_eq_true hf), NT.lin_eval hsub hred hl]
    · cases hf

/-! ## Frame slots -/

/-- Slot `off` of region `fr` after the writes (newest first): the newest write touching its
bytes is one 8-byte write of `v` there (`val v`), none touches it (`keep`), or another (`clob`). -/
inductive SlotR
  | val (v : Sym)
  | keep
  | clob

def slotR (fr off : Nat) : List Write → SlotR
  | [] => .keep
  | wr :: ws =>
    if wr.r = fr && wr.off = off && wr.n = 8 then .val wr.v
    else if wr.r = fr && wr.off < off + 8 && off < wr.off + wr.n then .clob
    else slotR fr off ws

theorem memByte_cons (env : Env) (wr : Write) (ws : List Write) (r j : Nat) :
    memByte env (wr :: ws) r j =
      if wr.covers r j then byteOf (wr.v.eval env) (j - wr.off) else memByte env ws r j := by
  cases h : wr.covers r j <;> simp [memByte, h]

theorem slotR_val {env : Env} {fr off : Nat} {v : Sym} :
    ∀ {ws : List Write}, slotR fr off ws = .val v → ∀ {t : Nat}, t < 8 →
      memByte env ws fr (off + t) = byteOf (v.eval env) t
  | [], h, _, _ => by simp [slotR] at h
  | wr :: ws, h, t, ht => by
    unfold slotR at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      rw [memByte_cons, if_pos (by simp [Write.covers, h1, h2, h3]; omega)]
      congr 1; omega
    · split at h
      · cases h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [memByte_cons, if_neg (by simp [Write.covers]; omega)]
        exact slotR_val h ht

theorem slotR_keep {env : Env} {fr off : Nat} :
    ∀ {ws : List Write}, slotR fr off ws = .keep → ∀ {t : Nat}, t < 8 →
      memByte env ws fr (off + t) = env.byte0 fr (off + t)
  | [], _, _, _ => rfl
  | wr :: ws, h, t, ht => by
    unfold slotR at h
    split at h
    · cases h
    · split at h
      · cases h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [memByte_cons, if_neg (by simp [Write.covers]; omega)]
        exact slotR_keep h ht

/-- Each target slot `(off, t)` of region `fr` (inside the `cfg.fs = 54800` frame bytes): its
newest write is an 8-byte write of a word reading as `t`, or no write touches it and a source
slot `(off, t0)` reads as `t`. -/
def chkSlots (fr : Nat) (lS : SState) (regs slots : List (Nat × NT)) (sub : Nat → Nat)
    (red : Nat → Option Nat) : List (Nat × NT) → Bool
  | [] => true
  | (off, t) :: tgt =>
    (decide (off + 8 ≤ 54800) && match slotR fr off lS.mem with
      | .val v => (match trSym fr regs slots red v with
        | some f => decide (f.norm = (NT.lin sub red t).norm)
        | none => false)
      | .keep => slots.any fun p =>
        decide (p.1 = off) && decide ((NT.lin id red p.2).norm = (NT.lin sub red t).norm)
      | .clob => false) && chkSlots fr lS regs slots sub red tgt

theorem slots_of_chk {fr : Nat} {lS : SState} {regs slots tgt : List (Nat × NT)}
    {sub : Nat → Nat} {red : Nat → Option Nat} {env : Env} {m mh m' : Machine} {k D n j j' : Nat}
    (hm : Match env lS m') (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh (regs.map fun p => (p.1, p.2.eval m k D n j)))
    (hs : SlotsAre mh (frame cfg m) (slots.map fun p => (p.1, p.2.eval m k D n j)))
    (hb : ∀ x, env.byte0 fr x = (mh.mem (frame cfg m + w x)).getD 0)
    (hfr : fr < lS.regions.length) (hsz : env.size fr = cfg.fs) (hbase : env.base fr = frame cfg m)
    (hsub : ∀ p, sg m D k n j' p = sg m D k n j (sub p))
    (hred : ∀ p v, red p = some v → sg m D k n j p = v)
    (hl : LoopOk m k D) (hlen : len m < 2 ^ 26)
    (hc : chkSlots fr lS regs slots sub red tgt = true) :
    SlotsAre m' (frame cfg m) (tgt.map fun p => (p.1, p.2.eval m k D n j')) := by
  have hregs : ∀ i t, i < 32 → (i, t) ∈ regs → env.vars i = NT.eval m k D n j t :=
    fun i t hi ht => (hv i hi).trans (hr.get (List.mem_map.2 ⟨(i, t), ht, rfl⟩))
  have hslots : ∀ off t, (off, t) ∈ slots → (Sym.init fr off 8).eval env = NT.eval m k D n j t :=
    fun off t ht => init_frame hb (hs.get (List.mem_map.2 ⟨(off, t), ht, rfl⟩))
  induction tgt with
  | nil => trivial
  | cons p tgt ih =>
    obtain ⟨off, t⟩ := p
    simp only [chkSlots, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hfs, hf⟩, hc⟩ := hc
    refine ⟨?_, ih hc⟩
    have hmem : ∀ i < 8,
        m'.mem (frame cfg m + w (off + i)) = some (memByte env lS.mem fr (off + i)) := by
      intro i hi; rw [← hbase]; exact hm.mem fr (off + i) hfr (by rw [hsz, cfg_fs]; omega)
    split at hf
    · next v hsl =>
      split at hf
      · next f htr =>
        intro i hi
        rw [hmem i hi, slotR_val hsl hi, trSym_eval hregs hslots hred hl hlen htr,
          Lin.eval_of_norm (of_decide_eq_true hf), NT.lin_eval hsub hred hl]
      · cases hf
    · next hsl =>
      obtain ⟨⟨o, t0⟩, hmem0, hp⟩ := List.any_eq_true.1 hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨rfl, hn⟩ := hp
      have h0 := hs.get (List.mem_map.2 ⟨(o, t0), hmem0, rfl⟩)
      have hv0 : NT.eval m k D n j t0 = NT.eval m k D n j' t := by
        rw [← NT.lin_eval (sub := id) (j' := j) (fun _ => rfl) hred hl t0, Lin.eval_of_norm hn,
          NT.lin_eval hsub hred hl]
      intro i hi
      rw [← hv0, hmem i hi, slotR_keep hsl hi, hb, h0 i hi]
      rfl
    · cases hf

/-! ## Example -/

/-- A leaf of the frame-only state `SF cfg`: four registers and two frame slots written. -/
def exS : SState :=
  { ((((SF cfg).setReg 5 (.bin .add (.var 19) (.lit 312))).setReg 6
      (.bin .sltu (.bin .add (.var 20) (.var 14)) (.var 21))).setReg 7
      (.bin .xor (.bin .sltu (.bin .add (.var 20) (.var 14)) (.var 21)) (.lit 1))).setReg 9
      (.bin .mul (.var 22) (.lit 104)) with
    mem := [⟨0, 400, 8, .bin .add (.var 20) (.var 14)⟩, ⟨0, 64, 8, .bin .mul (.init 0 72 8) (.lit 104)⟩] }

/-- Source registers `19 = items[dec] + 8`, `20 = numerator`, `14 = R`, `21 = D`, `22 = decimal`,
`23 = ord 2`; source slots `16 = ord 3`, `24 = ord 0` (known to be `0`), `72 = decimal`. The
target order reads position 1 at 2 and 2 at 3. -/
example {env : Env} {m mh m' : Machine} {k D n j j' : Nat}
    (hm : Match env exS m') (hv : ∀ i < 32, env.vars i = mh.reg (Fin.ofNat 32 i))
    (hr : RegsAre mh ([(19, NT.item 0 8), (20, .nm), (14, .dR), (21, .dD), (22, .dc), (23, .ord 2)].map
      fun p => (p.1, p.2.eval m k D n j)))
    (hs : SlotsAre mh (frame cfg m) ([(16, NT.ord 3), (24, .ord 0), (72, .dc)].map
      fun p => (p.1, p.2.eval m k D n j)))
    (hb : ∀ x, env.byte0 0 x = (mh.mem (frame cfg m + w x)).getD 0)
    (hsz : env.size 0 = cfg.fs) (hbase : env.base 0 = frame cfg m)
    (hsub : ∀ p, sg m D k n j' p = sg m D k n j (if p = 1 then 2 else if p = 2 then 3 else p))
    (hred : ∀ p v, (if p = 0 then some 0 else none) = some v → sg m D k n j p = v)
    (hl : LoopOk m k D) (hlen : len m < 2 ^ 26) :
    RegsAre m' ([(5, NT.item 3 8), (6, .flag), (7, .carry), (9, .d104), (19, .item 0 8),
      (23, .ord 1)].map fun p => (p.1, p.2.eval m k D n j')) ∧
    SlotsAre m' (frame cfg m) ([(400, NT.numR), (64, .d104), (16, .ord 2), (24, .c 0)].map
      fun p => (p.1, p.2.eval m k D n j')) :=
  ⟨regs_of_chk hm hv hr hs hb hsub hred hl hlen (by decide),
    slots_of_chk hm hv hr hs hb (by decide) hsz hbase hsub hred hl hlen (by decide)⟩

end ZesuExec.Fn.SortBlock.C10553
