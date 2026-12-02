import ZesuExec.Fn.F6.Exits
import ZesuExec.Vc.Tactics

/-!
# F6 leaf steps

What the leaf proofs of `Fn/F6/Leaves*.lean` share: frame words and tags across a leaf and a
call, the walk's field steps, the loop invariant `LInv`, the states after a callee for the
optional fields (`OSt`) and the required skips (`SSt`). No assertion of the plan and no image.
-/

namespace ZesuExec.Fn.F6
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

set_option linter.unusedSimpArgs false

/-! ## Helpers -/

/-- The loop variable at cuts that are not loop heads. -/
def c0 : Word := 0

/-- The 8 frame bytes at `off` hold `v`. -/
def FW (m mh : Machine) (off v : Nat) : Prop :=
  ∀ t < 8, mh.mem (frB m + BitVec.ofNat 64 (off + t)) = some (byteOf (BitVec.ofNat 64 v) t)

/-- The words a success leaf stores into the result. -/
def wsOf (lS : SState) : List Sym :=
  (List.range 9).map fun q => ((F2.wview lS.mem 1 (8 * q)).map (·.1)).getD (.lit 0)

/-- A tag word stored as `cat (bytes 1) _ 1` (the tag byte stored and read back in one run). -/
def tag1 : Sym → Bool
  | .cat (.bytes (.lit 1) 0 1) _ 1 => true
  | _ => false

/-- `succ_exit` with the words read off the leaf. -/
theorem succ_exit' {m mh mf : Machine} (n : Nums m) (hc : Fr m mh) {c : Word}
    {x : Nat → Option Sym} {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (hfr : SameOutside (InWritable (envC m mh c) (SC x)) mh mf)
    (hex : mf.pc = retT.eval (envC m mh c)) (hk : succOK lS (wsOf lS) = true)
    {vals : List Nat} (hw : walk (inputOf m) = some vals)
    (h0 : ((wsOf lS).getD 0 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 0 0))
    (h1 : ((wsOf lS).getD 1 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 1 0))
    (h2 : ((wsOf lS).getD 2 (.lit 0)).eval (envC m mh c) = BitVec.ofNat 64 (vals.getD 2 0))
    (h3 : OptSym (envC m mh c) ((wsOf lS).getD 3 (.lit 0)) ((wsOf lS).getD 4 (.lit 0)) vals[3]?)
    (h4 : OptSym (envC m mh c) ((wsOf lS).getD 5 (.lit 0)) ((wsOf lS).getD 6 (.lit 0)) vals[4]?)
    (h5 : OptSym (envC m mh c) ((wsOf lS).getD 7 (.lit 0)) ((wsOf lS).getD 8 (.lit 0)) vals[5]?) :
    Post m mf :=
  succ_exit n hc hm' hfr hex hk hw h0 h1 h2 h3 h4 h5

theorem tag1_eval {s : Sym} (h : tag1 s = true) (env : Env) : byteOf (s.eval env) 0 = 1 := by
  match s, h with
  | .cat (.bytes (.lit 1) 0 1) hi 1, _ =>
    simp only [Sym.eval]
    rw [byteOf_cat1]
    decide

theorem fw_eval {m mh : Machine} {c : Word} {off v : Nat} (h : FW m mh off v) :
    (Sym.init 0 off 8).eval (envC m mh c) = BitVec.ofNat 64 v :=
  init_word fun t ht => byte0_of (h t ht)

theorem tag_eval {m mh : Machine} {c : Word} {off : Nat}
    (h : mh.mem (frB m + BitVec.ofNat 64 off) = some 1) :
    byteOf ((Sym.init 0 off 8).eval (envC m mh c)) 0 = 1 := by
  rw [byteOf_init (by decide) (by decide)]; exact byte0_of h

theorem var_eval {m mh : Machine} {c : Word} (i : Fin 32) :
    (Sym.var i.val).eval (envC m mh c) = mh.reg i := (envC_facts m mh c).v i

theorem nout_of {m mh : Machine} {c : Word} {roff o r : Nat} (hs : NSt m mh roff o r) :
    NOut (envC m mh c) roff (sl m o r) := by
  obtain ⟨old, h⟩ := hs.res
  exact ⟨old, fun j hj => byte0_of (h j hj)⟩

/-- `fieldWalk` at an integer field is nextUint64's case split. -/
theorem fw_next {k : Kind} {later : List Kind} {rem : List Byte} {vals : List Nat} (hne : rem ≠ [])
    (hk : k.isInt = true) :
    fieldWalk (k :: later) rem vals = match F3.nextUint64 rem with
      | none => none
      | some (v, c) => fieldWalk later (rem.drop (c % 2 ^ 64)) (vals ++ [v.toNat]) := by
  cases hd : F2.decode rem with
  | error =>
    rw [fw_err hne hd]; simp [F3.nextUint64, hd]
  | success b h p =>
    rw [fw_ok hne hd, hk, if_pos rfl]
    simp only [F3.nextUint64, hd]
    cases b
    · dsimp only
      by_cases hp : p ≤ 8
      · rw [if_neg (by simp; omega), if_pos hp]
        have := F3.bigEndian_lt8 (l := (rem.drop h).take p) (by simp; omega)
        simp [Nat.mod_eq_of_lt this]
      · rw [if_pos (by simp; omega), if_neg hp]
    · simp

theorem xN_ok {m mh : Machine} {c : Word} : ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 →
    ∀ s, xN i.val = some s → s.eval (envC m mh c) = mh.reg i := by
  intro i _ _ _ s hs; simp [xN] at hs

theorem x18_ok {m mh : Machine} {c : Word} (r23 : mh.reg 23 = BitVec.ofNat 64 noneConst)
    (r24 : mh.reg 24 = frB m + BitVec.ofNat 64 160) (r18 : mh.reg 18 = frB m + BitVec.ofNat 64 232) :
    ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 →
    ∀ s, x18 i.val = some s → s.eval (envC m mh c) = mh.reg i := by
  have ef := envC_facts m mh c
  intro i _ _ _ s hs
  simp only [x18] at hs
  by_cases h23 : i.val = 23
  · simp only [h23, if_true, Option.some.injEq] at hs; subst hs
    rw [show i = 23 from Fin.ext h23, r23]; rfl
  by_cases h24 : i.val = 24
  · simp only [h24, if_true, Option.some.injEq] at hs; simp at hs; subst hs
    rw [show i = 24 from Fin.ext h24, r24]; simp [Sym.eval, ef.b0]
  by_cases h18 : i.val = 18
  · simp only [h18, if_true, Option.some.injEq] at hs; simp at hs; subst hs
    rw [show i = 18 from Fin.ext h18, r18]; simp [Sym.eval, ef.b0]
  simp [h23, h24, h18] at hs

theorem x16_ok {m mh : Machine} {c : Word} (r23 : mh.reg 23 = BitVec.ofNat 64 noneConst)
    (r24 : mh.reg 24 = frB m + BitVec.ofNat 64 160) :
    ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 →
    ∀ s, x16 i.val = some s → s.eval (envC m mh c) = mh.reg i := by
  have ef := envC_facts m mh c
  intro i _ _ _ s hs
  simp only [x16] at hs
  by_cases h23 : i.val = 23
  · simp only [h23, if_true, Option.some.injEq] at hs; subst hs
    rw [show i = 23 from Fin.ext h23, r23]; rfl
  by_cases h24 : i.val = 24
  · simp only [h24, if_true, Option.some.injEq] at hs; simp at hs; subst hs
    rw [show i = 24 from Fin.ext h24, r24]; simp [Sym.eval, ef.b0]
  simp [h23, h24] at hs

theorem x15_ok {m mh : Machine} {c : Word} (r23 : mh.reg 23 = BitVec.ofNat 64 noneConst) :
    ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 →
    ∀ s, x15 i.val = some s → s.eval (envC m mh c) = mh.reg i := by
  intro i _ _ _ s hs
  simp only [x15] at hs
  by_cases h23 : i.val = 23
  · simp only [h23, if_true, Option.some.injEq] at hs; subst hs
    rw [show i = 23 from Fin.ext h23, r23]; rfl
  simp [h23] at hs

set_option hygiene false in
/-- A leaf's conditions as hypotheses. -/
macro "conds" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    SBool.eval] at hcs))
theorem opt_none {env : Env} {vs ts : Sym} (h : ts = .lit 0) : OptSym env vs ts none := by
  subst h; exact ⟨by simp [Sym.eval], fun k hk => by cases hk⟩

/-! ## Frame bytes across a leaf and a call -/

theorem mb_none {env : Env} {ws : List Write} {r j : Nat} (h : F2.wview ws r j = none) :
    memByte env ws r j = env.byte0 r j := by
  rw [F2.memByte_wview, h]

theorem mb_some {env : Env} {ws : List Write} {r j k : Nat} {v : Sym}
    (h : F2.wview ws r j = some (v, k)) : memByte env ws r j = byteOf (v.eval env) k := by
  rw [F2.memByte_wview, h]

/-- A frame word the leaf did not write survives into `m2`. -/
theorem fw_keep {m mh m2 : Machine} {c : Word} {ws : List Write} {off v : Nat}
    (hm2 : ∀ t < 8, m2.mem (frB m + BitVec.ofNat 64 (off + t)) =
      some (memByte (envC m mh c) ws 0 (off + t)))
    (hnw : ∀ t < 8, F2.wview ws 0 (off + t) = none) (h : FW m mh off v) : FW m m2 off v := by
  intro t ht
  rw [hm2 t ht, mb_none (hnw t ht), (envC_facts m mh c).by0, (envC_facts m mh c).b0, h t ht]; rfl

theorem tag_keep {m mh m2 : Machine} {c : Word} {ws : List Write} {off : Nat}
    (hm2 : m2.mem (frB m + BitVec.ofNat 64 off) = some (memByte (envC m mh c) ws 0 off))
    (hnw : F2.wview ws 0 off = none) (h : mh.mem (frB m + BitVec.ofNat 64 off) = some 1) :
    m2.mem (frB m + BitVec.ofNat 64 off) = some 1 := by
  rw [hm2, mb_none hnw, (envC_facts m mh c).by0, (envC_facts m mh c).b0, h]; rfl

/-- A frame word the leaf wrote. -/
theorem fw_write {m mh m2 : Machine} {c : Word} {ws : List Write} {off v : Nat} {s : Sym}
    (hm2 : ∀ t < 8, m2.mem (frB m + BitVec.ofNat 64 (off + t)) =
      some (memByte (envC m mh c) ws 0 (off + t)))
    (hw : ∀ t < 8, F2.wview ws 0 (off + t) = some (s, t))
    (hs : s.eval (envC m mh c) = BitVec.ofNat 64 v) : FW m m2 off v := by
  intro t ht
  rw [hm2 t ht, mb_some (hw t ht), hs]

theorem tag_write {m mh m2 : Machine} {c : Word} {ws : List Write} {off : Nat}
    (hm2 : m2.mem (frB m + BitVec.ofNat 64 off) = some (memByte (envC m mh c) ws 0 off))
    (hw : F2.wview ws 0 off = some (.lit 1, 0)) :
    m2.mem (frB m + BitVec.ofNat 64 off) = some 1 := by
  rw [hm2, mb_some hw]; rfl

/-- nextUint64's success: the consumed length fits the slice. -/
theorem next_le {rem : List Byte} {v : Word} {c : Nat} (hn : F3.nextUint64 rem = some (v, c)) :
    c % 2 ^ 64 ≤ rem.length := by
  unfold F3.nextUint64 at hn
  split at hn
  · next b h p hd =>
    split at hn
    · cases hn; exact (F3.decode_success hd).2.1
    · cases hn
  · cases hn

theorem reg_eval {m mh mf : Machine} {c : Word} {lS : SState} (hm' : Match (envC m mh c) lS mf)
    (i : Fin 32) : mf.reg i = (lS.reg i.val).eval (envC m mh c) := (hm'.regs i).symm
/-! ## Field 16 (`F6+0x4e4`, the optional skip after the base fee) -/

theorem cond_len {r x : Nat} (hr : r < 2 ^ 64)
    (h : (BitVec.ofNat 64 r == BitVec.ofNat 64 x) = true) : r = x % 2 ^ 64 :=
  (len_eq hr).mp (by simpa using h)

theorem cond_len' {r x : Nat} (hr : r < 2 ^ 64)
    (h : (BitVec.ofNat 64 r != BitVec.ofNat 64 x) = true) : r ≠ x % 2 ^ 64 :=
  fun h' => by rw [← (len_eq hr).mpr h'] at h; simp at h

theorem DSt.r64 {m mh : Machine} (n : Nums m) {off o r : Nat} (hs : DSt m mh off o r) :
    r < 2 ^ 64 := by
  have := hs.fit; have := n.inHi; unfold Layout.inputHi at this; omega
/-! ## Fields 12..14 (optional skips at `F6+0x400`, `F6+0x438`, `F6+0x464`) -/

/-- The state after decodeItem for an optional skip field `k` (12..14): outcome at 104,
the slice in `s3, s2`, the three required values in `s5, s6, s4`. -/
structure OSt (m mh : Machine) (k o r v0 v1 v2 : Nat) : Prop where
  d : DSt m mh 104 o r
  r19 : mh.reg 19 = m.reg 11 + BitVec.ofNat 64 o
  r18 : mh.reg 18 = BitVec.ofNat 64 r
  r21 : mh.reg 21 = BitVec.ofNat 64 v0
  r22 : mh.reg 22 = BitVec.ofNat 64 v1
  r20 : mh.reg 20 = BitVec.ofNat 64 v2
  pos : 0 < r
  wk : walk (inputOf m) = fieldWalk (schedule.drop k) (sl m o r) [v0, v1, v2]

/-- The decoded optional skip: its outcome words and the walk after it. -/
theorem OSt.step {m mh : Machine} {k o r v0 v1 v2 : Nat} (hs : OSt m mh k o r v0 v1 v2)
    (hk : schedule[k]? = some .optSkip) :
    (F2.decode (sl m o r) = .error ∧ F6.walk (inputOf m) = none ∧
      (Sym.init 0 136 2).eval (envC m mh c0) = BitVec.ofNat 64 4) ∨
    ∃ h p, (Sym.init 0 136 2).eval (envC m mh c0) = BitVec.ofNat 64 0 ∧
      (Sym.init 0 128 8).eval (envC m mh c0) = BitVec.ofNat 64 (h + p) ∧
      (h + p) % 2 ^ 64 ≤ r ∧
      walk (inputOf m) = fieldWalk (schedule.drop (k + 1)) (sl m (o + (h + p) % 2 ^ 64)
        (r - (h + p) % 2 ^ 64)) [v0, v1, v2] := by
  have hO : Out (envC m mh c0) 104 (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) := out_of hs.d.out
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.d.fit] at h; have := hs.pos; omega
  have hw := hs.wk
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hk).1,
    (List.getElem?_eq_some_iff.mp hk).2] at hw
  cases hd : F2.decode (sl m o r) with
  | error => exact .inl ⟨rfl, by rw [hw, fw_err hne hd], out_err hO hd⟩
  | success b h p =>
    obtain ⟨hst, -, -, hcw, -⟩ := out_ok hO hd
    have hc := (F3.decode_success hd).2.1
    rw [sl_length m hs.d.fit] at hc
    rw [fw_ok hne hd] at hw
    simp only [Kind.isInt, Bool.false_eq_true, if_false, sl_drop] at hw
    exact .inr ⟨h, p, hst, hcw, hc, hw⟩
/-! ## The three byte loops (`F6+0x2d0`, `F6+0x334`, `F6+0x39c`) -/

def curL : Sym := .bin .add (.ptr 2 1) (.var 32)
def accL (acc : Nat) : Sym := .bin .or (.bin .sll (.var acc) (.lit 8)) (.initx 2 0 (.var 32) 1 1)

/-- The loop head after `j` of the `p` payload bytes at input offset `o + h`; `mh0` is the
machine at the loop entry, which the loop changes only in `a1`, `a3` and the accumulator. -/
structure LInv (m mh0 mh : Machine) (acc : Fin 32) (lh o h p j : Nat) : Prop where
  pc : mh.pc.toNat = lh
  regs : ∀ i : Fin 32, i.val ≠ 11 → i.val ≠ 13 → i ≠ acc → mh.reg i = mh0.reg i
  mem : mh.mem = mh0.mem
  fr : Fr m mh0
  fit : o + h + p ≤ (m.reg 12).toNat
  p8 : p ≤ 8
  jp : j < p
  acc : mh.reg acc = BitVec.ofNat 64 (F2.bigEndian (sl m (o + h) j))
  cur : mh.reg 11 = m.reg 11 + BitVec.ofNat 64 (o + h + j)
  last : mh.reg 12 = m.reg 11 + BitVec.ofNat 64 (o + h + p)

theorem LInv.frm {m mh0 mh : Machine} {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) (hacc : acc.val = 20 ∨ acc.val = 21 ∨ acc.val = 22) :
    Fr m mh := by
  have hc := hI.fr
  have g : ∀ i : Fin 32, i.val ∈ [2, 8, 9, 25, 26, 27] → mh.reg i = mh0.reg i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact hI.regs i (by omega) (by omega) (fun h' => by subst h'; omega)
  refine ⟨(g 2 (by decide)).trans hc.r2, (g 8 (by decide)).trans hc.r8, (g 9 (by decide)).trans hc.r9,
    fun i hi => ?_, ?_, ?_, ?_⟩
  · have : i.val ∈ [2, 8, 9, 25, 26, 27] := by
      simp only [calleeVars, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; omega
    exact (g i this).trans (hc.rk i hi)
  · rw [hI.mem]; exact hc.saved
  · rw [hI.mem]; exact hc.pres
  · intro a ha; rw [hI.mem]; exact hc.so a ha

theorem sl_succ (m : Machine) {a j : Nat} (hj : a + j < (m.reg 12).toNat) :
    sl m a (j + 1) = sl m a j ++ [(m.mem (m.reg 11 + BitVec.ofNat 64 (a + j))).getD 0] := by
  unfold sl
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem (by rw [inputOf_length]; omega)]
  simp [F2.bytesOf]

theorem LInv.byte {m mh0 mh : Machine} (n : Nums m) {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) (c : Word) :
    (envC m mh c).byte0 2 (o + h + j) = (m.mem (m.reg 11 + BitVec.ofNat 64 (o + h + j))).getD 0 := by
  have ef := envC_facts m mh c
  rw [ef.by0, ef.b2, hI.mem, hI.fr.inMem n (by have := hI.fit; have := hI.jp; omega)]

theorem LInv.acc_eval {m mh0 mh : Machine} (n : Nums m) {acc : Fin 32} {lh o h p j : Nat}
    (hI : LInv m mh0 mh acc lh o h p j) :
    (accL acc.val).eval (envC m mh (BitVec.ofNat 64 (o + h + j))) =
      BitVec.ofNat 64 (F2.bigEndian (sl m (o + h) (j + 1))) := by
  have ef := envC_facts m mh (BitVec.ofNat 64 (o + h + j))
  have hfit := hI.fit; have hjp := hI.jp; have hp8 := hI.p8
  have hlen := n.inHi; unfold Layout.inputHi at hlen
  have hhj : (BitVec.ofNat 64 (o + h + j)).toNat = o + h + j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [sl_succ m (by omega), F2.bigEndian_append]
  have hlt : F2.bigEndian (sl m (o + h) j) < 2 ^ 56 := by
    refine Nat.lt_of_lt_of_le (F2.bigEndian_lt _) ?_
    have : (sl m (o + h) j).length ≤ 7 := by rw [sl_length m (by omega)]; omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
  simp only [accL, Sym.eval, BinOp.eval, F2.ofBytes1, ef.v32]
  rw [show (envC m mh (BitVec.ofNat 64 (o + h + j))).vars acc.val = mh.reg acc from ef.v acc,
    hI.acc, hhj]
  try simp only [Nat.reduceMod, Nat.reducePow]
  rw [Nat.zero_add, Nat.one_mul, hI.byte n, show o + h + j = o + h + j from rfl]
  exact F2.shl_or _ _ hlt

theorem cur_eval {m mh : Machine} {a : Nat} :
    curL.eval (envC m mh (BitVec.ofNat 64 a)) = m.reg 11 + BitVec.ofNat 64 (a + 1) := by
  have ef := envC_facts m mh (BitVec.ofNat 64 a)
  simp only [curL, Sym.eval, BinOp.eval, ef.b2, ef.v32]
  rw [show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat]
  congr 2; omega

theorem xL_ok {m mh : Machine} {a : Nat} (h11 : mh.reg 11 = m.reg 11 + BitVec.ofNat 64 a) :
    ∀ i : Fin 32, i.val ≠ 2 → i.val ≠ 8 → i.val ≠ 9 →
    ∀ s, xL i.val = some s → s.eval (envC m mh (BitVec.ofNat 64 a)) = mh.reg i := by
  have ef := envC_facts m mh (BitVec.ofNat 64 a)
  intro i _ _ _ s hs
  simp only [xL] at hs
  by_cases h : i.val = 11
  · simp only [h, if_true, Option.some.injEq] at hs; subst hs
    rw [show i = 11 from Fin.ext h, h11]
    simp [Sym.eval, BinOp.eval, ef.b2, ef.v32]
  · simp [h] at hs

/-- A back edge: the loop head again, one byte further. -/
abbrev BackOK (acc lh : Nat) (l : Leaf) : Prop :=
  l.exit = .at lh ∧ l.conds = [.ne curL (.var 12)] ∧ l.obligs = [.inBounds 2 0 (.var 32) 1 1] ∧
    l.S.steps = 5 ∧ l.S.mem = [] ∧ l.S.regions = regionsR ∧ l.S.reg 11 = curL ∧
    l.S.reg acc = accL acc ∧ ∀ i < 32, i ≠ 11 → i ≠ 13 → i ≠ acc → l.S.reg i = (SC xL).reg i

theorem add_small_inj {a : Word} {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63)
    (h : a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add] at this
  have := a.isLt
  omega
/-! ## The required integers (fields 9..11, outcome at 280) -/

theorem sl_payload (m : Machine) {o r h p : Nat} (hhp : h + p ≤ r) :
    ((sl m o r).drop h).take p = sl m (o + h) p := by
  simp only [sl, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

/-- decodeItem's outcome for a required integer field, and the walk after it. -/
theorem int_step {m mh : Machine} {o r : Nat} {later : List Kind} {vals : List Nat}
    (hs : DSt m mh 280 o r) (hw : walk (inputOf m) = fieldWalk (.reqInt :: later) (sl m o r) vals) :
    (walk (inputOf m) = none ∧ (Sym.init 0 312 2).eval (envC m mh c0) = BitVec.ofNat 64 4) ∨
    ∃ b h p, (Sym.init 0 312 2).eval (envC m mh c0) = BitVec.ofNat 64 0 ∧
      (Sym.bin .and (.init 0 296 1) (.lit 1)).eval (envC m mh c0) =
        BitVec.ofNat 64 (if b then 1 else 0) ∧
      (Sym.init 0 288 8).eval (envC m mh c0) = BitVec.ofNat 64 p ∧
      (Sym.init 0 304 8).eval (envC m mh c0) = BitVec.ofNat 64 (h + p) ∧ p < 2 ^ 64 ∧
      (b = true ∨ 8 < p → walk (inputOf m) = none) ∧
      (b = false → p ≤ 8 → h + p ≤ r ∧
        (0 < p → (Sym.init 0 280 8).eval (envC m mh c0) = m.reg 11 + BitVec.ofNat 64 (o + h)) ∧
        walk (inputOf m) = fieldWalk later (sl m (o + (h + p)) (r - (h + p)))
          (vals ++ [F2.bigEndian (sl m (o + h) p)])) := by
  have hO : Out (envC m mh c0) 280 (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) := out_of hs.out
  cases hd : F2.decode (sl m o r) with
  | error =>
    refine .inl ⟨?_, out_err hO hd⟩
    rw [hw]
    by_cases hne : sl m o r = []
    · rw [hne]; rfl
    · exact fw_err hne hd
  | success b h p =>
    have hne : sl m o r ≠ [] := fun h' => by rw [h'] at hd; simp [F2.decode] at hd
    obtain ⟨hh9, hc, h128, hp64⟩ := F3.decode_success hd
    rw [sl_length m hs.fit] at hc
    obtain ⟨hst, hfl, hpl, hcw, hptr⟩ := out_ok hO hd
    rw [fw_ok hne hd] at hw
    simp only [Kind.isInt, if_true] at hw
    refine .inr ⟨b, h, p, hst, hfl, hpl, hcw, hp64, fun hb => ?_, fun hb hp8 => ?_⟩
    · rw [hw, if_pos (by rcases hb with rfl | hb <;> simp [*])]
    · subst hb
      rw [Nat.mod_eq_of_lt (show h + p < 2 ^ 64 by omega)] at hc hw
      rw [if_neg (by simp; omega), sl_drop, sl_payload m hc] at hw
      refine ⟨hc, fun hp0 => ?_, hw⟩
      rw [hptr, if_neg (fun h' => by have := h128 h'; omega), ofNat_add_ofNat]
theorem ult8 {p : Nat} (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 8).ult (BitVec.ofNat 64 p) = decide (8 < p) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hp]

theorem beq0 {p : Nat} (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 p == BitVec.ofNat 64 0) = decide (p = 0) := by
  by_cases h : p = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 p ≠ BitVec.ofNat 64 0 := fun h' => by
      have := congrArg BitVec.toNat h'; simp [Nat.mod_eq_of_lt hp] at this; omega
    simp [this, h]

theorem flag0 (b : Bool) : (BitVec.ofNat 64 (if b then 1 else 0) == BitVec.ofNat 64 0) = !b := by
  cases b <;> rfl

theorem adv_len' {r x : Nat} (hr : r < 2 ^ 64) (hx : x ≤ r) :
    BitVec.ofNat 64 r - BitVec.ofNat 64 x = BitVec.ofNat 64 (r - x) := by
  rw [adv_len hr (by rw [Nat.mod_eq_of_lt (by omega)]; omega), Nat.mod_eq_of_lt (by omega)]

theorem bigEndian_sl0 (m : Machine) (a : Nat) : F2.bigEndian (sl m a 0) = 0 := by
  simp [sl, F2.bigEndian]

set_option hygiene false in
/-- The conditions of an integer field's leaf as Boolean facts. -/
macro "iconds" : tactic => `(tactic| (
  conds
  simp only [hst, hfl, hpl, Sym.eval_lit, ult8 hp64, beq0 hp64, flag0, Bool.not_not,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_self_eq_true,
    Bool.true_and, Bool.and_true] at hcs))
/-! ## The required skips (fields 0..8, outcome at 64) -/

/-- The state after decodeItem for required skip field `k`: outcome at 64, the slice start in
`s3` and its length in `rR`. -/
structure SSt (m mh : Machine) (k : Nat) (rR : Fin 32) (o r : Nat) : Prop where
  d : DSt m mh 64 o r
  r19 : mh.reg 19 = m.reg 11 + BitVec.ofNat 64 o
  rr : mh.reg rR = BitVec.ofNat 64 r
  pos : 0 < r
  wk : walk (inputOf m) = fieldWalk (schedule.drop k) (sl m o r) []

theorem SSt.step {m mh : Machine} {k : Nat} {rR : Fin 32} {o r : Nat} (hs : SSt m mh k rR o r)
    (hk : schedule[k]? = some .reqSkip) :
    (F6.walk (inputOf m) = none ∧ (Sym.init 0 96 2).eval (envC m mh c0) = BitVec.ofNat 64 4) ∨
    ∃ h p, (Sym.init 0 96 2).eval (envC m mh c0) = BitVec.ofNat 64 0 ∧
      (Sym.init 0 88 8).eval (envC m mh c0) = BitVec.ofNat 64 (h + p) ∧
      (h + p) % 2 ^ 64 ≤ r ∧
      F6.walk (inputOf m) = fieldWalk (schedule.drop (k + 1)) (sl m (o + (h + p) % 2 ^ 64)
        (r - (h + p) % 2 ^ 64)) [] := by
  have hO : Out (envC m mh c0) 64 (m.reg 11 + BitVec.ofNat 64 o) (sl m o r) := out_of hs.d.out
  have hne : sl m o r ≠ [] := fun h => by rw [sl_nil hs.d.fit] at h; have := hs.pos; omega
  have hw := hs.wk
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hk).1,
    (List.getElem?_eq_some_iff.mp hk).2] at hw
  cases hd : F2.decode (sl m o r) with
  | error => exact .inl ⟨by rw [hw, fw_err hne hd], out_err hO hd⟩
  | success b h p =>
    obtain ⟨hst, -, -, hcw, -⟩ := out_ok hO hd
    have hc := (F3.decode_success hd).2.1
    rw [sl_length m hs.d.fit] at hc
    rw [fw_ok hne hd] at hw
    simp only [Kind.isInt, Bool.false_eq_true, if_false, sl_drop] at hw
    exact .inr ⟨h, p, hst, hcw, hc, hw⟩

end ZesuExec.Fn.F6
