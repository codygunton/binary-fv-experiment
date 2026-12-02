import ZesuExec.Fn.DTF.AuthExit

/-!
# DTF: the tuple's fields (programme plan S7 step 4)

The front half of the `txAuthList` loop: `decodeItem` on the list cursor (`DTF+0x1fc4`), the tuple a
list (`DTF+0x1fe0`, `AuthTup 0 0`), then per field (chainId, address, nonce, yParity, r, s) the
return of its `decodeItem` on the field cursor `s6`/`s7`: the field passes `auth`'s check
(`tupLen`, `TupOk`; not a list, the leaf's bound); an empty field moves the cursor by the consumed
length and calls `decodeItem` on the next field; a nonempty one enters its byte loop (`CurOk` from
the outcome, the `nx` clause); the loop's exit moves the cursor by the consumed word at `S-0x78`
and calls `decodeItem` on the next field. Tools: the tuple state without the field cursor
(`TupC`), a field return site's state and outcome (`tup_ret`, `tup_field`), the cursor's advance
(`tup_adv`), a field's `decodeItem` call (`field_call`), a byte loop's entry (`loop_entry`,
`beL_budget`) and head (`tup_src`).
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

variable {img : Image}

set_option maxRecDepth 20000

/-! ## The tuple state without the field cursor -/

/-- `AuthTup` without the field cursor and the `nx` clause. -/
def TupC (σ : Sig) (m : Machine) (Xl : List (Word × Nat)) (c h p n j ht pt : Nat) : Prop :=
  AuthOut σ m n j c h p ∧ m.load (σ.fr + w 0x50) 8 = some (w n) ∧ AuthBuf σ m Xl n 0 ∧
    F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) = .success true ht pt ∧
    ht + pt ≤ p - j ∧ m.load (σ.fr + w 0x48) 8 = some (w (ht + pt))

theorem tup_of {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} {c h p n j ht pt b f q : Nat}
    {nx : Bool} (hc : TupC σ m Xl c h p n j ht pt) (hbq : b ≤ q) (hfq : f ≤ q) (hqp : q ≤ pt)
    (r22 : m.reg 22 = σ.inp + w (c + h + j + ht + q)) (r23 : m.reg 23 = w (pt - q))
    (hsf : skip f (tupPay σ c h p j ht pt) = some q) (hok : TupOk (tupPay σ c h p j ht pt) f)
    (hnx : nx = true → TupOk (tupPay σ c h p j ht pt) (f + 1) ∧
      ∃ k, m.load (σ.fr + w 0x2f8) 8 = some (w k) ∧ 1 ≤ k ∧ q + k ≤ pt ∧
        skip (f + 1) (tupPay σ c h p j ht pt) = some (q + k))
    (hv : TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f nx) :
    AuthTup σ m Xl b f nx := by
  obtain ⟨ho, l50, hb, hd, hle, l48⟩ := hc
  exact ⟨c, h, p, n, j, ht, pt, q, ho, l50, hb, hd, hle, l48, hbq, hfq, hqp, r22, r23, hsf, hok,
    hnx, hv⟩

theorem of_tup {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} {b f : Nat} {nx : Bool}
    (ht : AuthTup σ m Xl b f nx) :
    ∃ c h p n j ht pt q, TupC σ m Xl c h p n j ht pt ∧ b ≤ q ∧ f ≤ q ∧ q ≤ pt ∧
      m.reg 22 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 23 = w (pt - q) ∧
      skip f (tupPay σ c h p j ht pt) = some q ∧ TupOk (tupPay σ c h p j ht pt) f ∧
      (nx = true → TupOk (tupPay σ c h p j ht pt) (f + 1) ∧
        ∃ k, m.load (σ.fr + w 0x2f8) 8 = some (w k) ∧ 1 ≤ k ∧ q + k ≤ pt ∧
          skip (f + 1) (tupPay σ c h p j ht pt) = some (q + k)) ∧
      TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f nx := by
  obtain ⟨c, h, p, n, j, ht, pt, q, ho, l50, hb, hd, hle, l48, hbq, hfq, hqp, r22, r23, hsf, hok,
    hnx, hv⟩ := ht
  exact ⟨c, h, p, n, j, ht, pt, q, ⟨ho, l50, hb, hd, hle, l48⟩, hbq, hfq, hqp, r22, r23, hsf, hok,
    hnx, hv⟩

/-- The frame words `TupC` names. -/
def tupSlots : List Nat := [0x70, 0x68, 0x30, 0x58, 0x60, 0x50, 0x48]

theorem tupC_mono {σ : Sig} {m m' : Machine} {Xl : List (Word × Nat)} {c h p n j ht pt : Nat}
    (hk : ∀ o ∈ tupSlots, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8) (hX : BlkKept Xl m m')
    (hc : TupC σ m Xl c h p n j ht pt) : TupC σ m' Xl c h p n j ht pt := by
  obtain ⟨ho, l50, hb, hd, hle, l48⟩ := hc
  refine ⟨authOut_mono (hk _ (by decide)) (hk _ (by decide)) (hk _ (by decide)) ho, ?_,
    authBuf_mono (hk _ (by decide)) (hk _ (by decide)) hX hb, hd, hle, ?_⟩
  · rw [hk _ (by decide)]; exact l50
  · rw [hk _ (by decide)]; exact l48

/-- The leaf keeps the frame words `os`. -/
def slotsKept (d : CutData) (l : Leaf) (os : List Nat) : Bool :=
  os.all fun o => (Loc.slot o).sym l.S == (Loc.slot o).sym d.shape.S

theorem kept_load {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {os : List Nat} (hk : slotsKept d l os = true) (hos : ∀ o ∈ os, o + 8 ≤ frameBytes) :
    ∀ o ∈ os, m'.load (σ.fr + w o) 8 = m.load (σ.fr + w o) 8 := by
  intro o ho
  unfold slotsKept at hk
  simp only [List.all_eq_true, beq_iff_eq] at hk
  exact ctx_load C (hos o ho) (hk o ho)

theorem tupC_keep {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hk : slotsKept d l tupSlots = true) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m')
    {c h p n j ht pt : Nat} (hc : TupC σ m Xl c h p n j ht pt) : TupC σ m' Xl c h p n j ht pt :=
  tupC_mono (kept_load C hk (by decide)) hX hc

theorem blkKept_trans {X : List (Word × Nat)} {m1 m2 m3 : Machine} (h1 : BlkKept X m1 m2)
    (h2 : BlkKept X m2 m3) : BlkKept X m1 m3 :=
  fun b hb j hj => (h2 b hb j hj).trans (h1 b hb j hj)

/-! ## The fields' values -/

theorem tupV_zero (σ : Sig) (m : Machine) (tp : List Byte) (base : Nat) : TupV σ m tp base 0 false :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The frame words of field `f`'s value once read (chainId, nonce, yParity, r). -/
def fldSlots : Nat → List Nat
  | 0 => [216, 168, 160, 224]
  | 2 => [208]
  | 3 => [200]
  | 4 => [184, 136, 128, 192]
  | _ => []

/-- Field `f`'s value where `TupV` keeps it once read. -/
def FldV (σ : Sig) (m : Machine) (tp : List Byte) : Nat → Prop
  | 1 => ∃ a, m.load (σ.fr + w 0x78) 8 = some (σ.inp + w a) ∧
      (σ.payload.drop a).take 20 = (tupFld tp 1).2
  | f => LimbsAt σ m ((fldSlots f).map .slot) (be (tupFld tp f).2)

theorem tupV_succ {σ : Sig} {m : Machine} {tp : List Byte} {base f : Nat} (hf : f ≤ 4)
    (hv : TupV σ m tp base f false) (hn : FldV σ m tp f) : TupV σ m tp base (f + 1) false := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hv
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => absurd h (by decide)⟩
  · by_cases hk : 1 ≤ f
    · exact h1 hk
    · obtain rfl : f = 0 := by omega
      exact hn
  · by_cases hk : 2 ≤ f
    · exact h2 hk
    · obtain rfl : f = 1 := by omega
      exact hn
  · by_cases hk : 3 ≤ f
    · exact h3 hk
    · obtain rfl : f = 2 := by omega
      exact hn
  · by_cases hk : 4 ≤ f
    · exact h4 hk
    · obtain rfl : f = 3 := by omega
      exact hn
  · by_cases hk : 5 ≤ f
    · exact h5 hk
    · obtain rfl : f = 4 := by omega
      exact hn

/-- An empty field `f` (chainId, nonce, yParity, r) read: its frame words zero. -/
theorem fldV_zero {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {tp : List Byte} {f : Nat} (hf : f ≠ 1) (h0 : (tupFld tp f).2 = [])
    (hz : (fldSlots f).all (fun o => decide (o + 8 ≤ frameBytes) && readConst l.S 0 o 8 == .lit 0)
      = true) : FldV σ m' tp f := by
  have e : FldV σ m' tp f = LimbsAt σ m' ((fldSlots f).map .slot) (be (tupFld tp f).2) := by
    unfold FldV; split
    · exact absurd rfl hf
    · rfl
  rw [e, h0]
  intro i hi
  have hz0 : limb (be []) i = 0 := by simp [limb, be, F2.bigEndian, w]
  rw [hz0]
  simp only [List.length_map] at hi
  have hm := List.all_eq_true.mp hz _ (List.getElem_mem hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  simp only [List.getElem_map, Loc.word]
  rw [wordAt_of_load (ctx_word C (s := .lit 0) hm.1 hm.2)]
  rfl

/-- The empty field: no payload. -/
theorem fld_nil {tp : List Byte} {f q : Nat} {l : Bool} {h' : Nat} (hs : skip f tp = some q)
    (hd : F2.decode (tp.drop q) = .success l h' 0) : (tupFld tp f).2 = [] := by
  rw [tupFld_of hs hd]; simp [TX.itemPayload]

/-- Field `f`'s offset in the tuple payload and its length, from its check. -/
theorem fld_of {tp : List Byte} {f q h' p0 : Nat} (hs : skip f tp = some q)
    (hd : F2.decode (tp.drop q) = .success false h' p0) (hfit : q + (h' + p0) ≤ tp.length) :
    (tupFld tp f).1 = q + h' ∧ (tupFld tp f).2.length = p0 := by
  rw [tupFld_of hs hd]
  refine ⟨rfl, ?_⟩
  simp only [TX.itemPayload, List.length_take, List.length_drop]
  omega

/-! ## The field return sites' `SiteX` -/

theorem siteX_tup0 {pc : Nat} (hpc : pc = addr% DTF + 0x2020 ∨ pc = addr% DTF + 0x20f4) {σ : Sig}
    {m : Machine} {Xl : List (Word × Nat)} :
    SiteX pc σ m Xl ↔ AuthTup σ m Xl 0 (tupF pc) false ∧ m.reg 11 = m.reg 22 ∧
      m.reg 12 = m.reg 23 := by
  rcases hpc with rfl | rfl <;>
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true, or_true, or_false]

theorem siteX_tup21 {pc : Nat} (hpc : pc = addr% DTF + 0x2148 ∨ pc = addr% DTF + 0x21c8 ∨ pc = addr% DTF + 0x2248)
    {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} :
    SiteX pc σ m Xl ↔ AuthTup σ m Xl 21 (tupF pc) false ∧ AddrOk σ m ∧ m.reg 11 = m.reg 22 ∧
      m.reg 12 = m.reg 23 := by
  rcases hpc with rfl | rfl | rfl <;>
    simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true, or_true, or_false]

theorem siteX_end {σ : Sig} {m : Machine} {Xl : List (Word × Nat)} :
    SiteX addr% DTF + 0x2314 σ m Xl ↔ AuthEnd σ m Xl 5 true false := by
  simp only [SiteX, AuthSite, Nat.reduceEqDiff, if_false, if_true, or_false]

/-- After the tuple's fifth field, `decodeItem` on `s` at `q`: the tuple consumed `ht + pt ≥ 22`
bytes, its first five fields checked and read. -/
theorem end_of {σ : Sig} {m : Machine} (hpre : PreAt img σ.A σ.g σ.m) (h4 : σ.t = 4)
    {Xl : List (Word × Nat)} {c h p n j ht pt q : Nat} (hc : TupC σ m Xl c h p n j ht pt)
    (h22 : 22 ≤ ht + pt)
    (ha : AddrOk σ m) (h5 : 5 ≤ q) (hqp : q ≤ pt)
    (hs5 : skip 5 (tupPay σ c h p j ht pt) = some q) (hok : TupOk (tupPay σ c h p j ht pt) 5)
    (hv : TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) 5 false)
    (a11 : m.reg 11 = σ.inp + w (c + h + j + ht + q)) (a12 : m.reg 12 = w (pt - q)) :
    AuthEnd σ m Xl 5 true false := by
  obtain ⟨ho, l50, hb, hd, hle, l48⟩ := hc
  obtain ⟨hjp, hle', -⟩ := out_n hpre h4 ho
  have hlen := len_lt32 hpre
  refine ⟨c, h, p, n, j, ht, pt, q, ⟨ho, l50, hb, ?_, h22, l48, ha, hd, hle, h5, hqp, hs5, hok,
    hv⟩, fun _ => ⟨a11, a12⟩⟩
  rw [skip_snoc ho.2.1 (by rw [itemPayload_drop]; exact hd), TX.itemConsumed,
    Nat.mod_eq_of_lt (by omega)]


/-! ## Evaluating the leaves' symbols -/

theorem eval_ptr30 (sh : Shape) (σ : Sig) (m : Machine) :
    (Sym.ptr 3 0).eval (envOf sh σ m) = σ.inp := by
  simp only [Sym.eval, env_base3]; simp

theorem eval_var_reg {sh : Shape} {σ : Sig} {m : Machine} {i : Nat} (h1 : 32 ≤ i) (h2 : i < 64) :
    (Sym.var i).eval (envOf sh σ m) = m.reg (Fin.ofNat 32 (i - 32)) - σ.inp := by
  simp [Sym.eval, envOf, show ¬ i < 32 by omega, h2]

theorem eval_var_lo {sh : Shape} {σ : Sig} {m : Machine} {i : Nat} (h : i < 32) :
    (Sym.var i).eval (envOf sh σ m) = m.reg (Fin.ofNat 32 i) := by
  simp [Sym.eval, envOf, h]

/-- `inp + (word − inp)`: a frame word as the leaf reads it. -/
theorem eval_ptr_var {sh : Shape} {σ : Sig} {m : Machine} {i : Nat} (h : 64 ≤ i) :
    (Sym.bin .add (.ptr 3 0) (.var i)).eval (envOf sh σ m) =
      TX.wordAt m (σ.fr + w (8 * (i - 64))) := by
  simp only [Sym.eval_bin, BinOp.eval, eval_ptr30, var_slot h]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- Two registers the leaf sets alike. -/
theorem ctx_same {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {i i' : Nat} (hi : i < 32) (hi' : i' < 32) (h : l.S.reg i = l.S.reg i') :
    m'.reg (Fin.ofNat 32 i) = m'.reg (Fin.ofNat 32 i') := by
  rw [reg_eval C.hm' hi, reg_eval C.hm' hi', h]

/-! ## The field cursor's advance -/

/-- `s6 + k`, `k` the consumed word at `S-0x78`. -/
def advSym : Sym := .bin .add (.bin .add (.ptr 3 0) (.var 54)) (.init 0 760 8)

/-- `s7 - k`. -/
def lenSym : Sym := .bin .sub (.var 23) (.init 0 760 8)

theorem adv_reg {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {r : Nat} (hr : r < 32) (h : l.S.reg r = advSym) {X k : Nat} (h22 : m.reg 22 = σ.inp + w X)
    (hkv : (Sym.init 0 760 8).eval (envOf d.shape σ m) = w k) :
    m'.reg (Fin.ofNat 32 r) = σ.inp + w (X + k) := by
  rw [reg_eval C.hm' hr, h]
  simp only [advSym, Sym.eval_bin, BinOp.eval, hkv, eval_ptr30,
    eval_var_reg (show 32 ≤ 54 by decide) (show 54 < 64 by decide)]
  rw [show (Fin.ofNat 32 (54 - 32) : Fin 32) = 22 from rfl, h22]
  simp only [w]; rw [BitVec.add_comm σ.inp (BitVec.ofNat 64 X), BitVec.add_sub_cancel,
    add_add_ofNat]

theorem len_reg {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {r : Nat} (hr : r < 32) (h : l.S.reg r = lenSym) {N k : Nat} (h23 : m.reg 23 = w N)
    (hkv : (Sym.init 0 760 8).eval (envOf d.shape σ m) = w k) (hkN : k ≤ N) (hN : N < 2 ^ 64) :
    m'.reg (Fin.ofNat 32 r) = w (N - k) := by
  rw [reg_eval C.hm' hr, h]
  simp only [lenSym, Sym.eval_bin, BinOp.eval, hkv, eval_var_lo (show 23 < 32 by decide)]
  rw [show (Fin.ofNat 32 23 : Fin 32) = 23 from rfl, h23]
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The leaf moves the field cursor by `k` (`s6 += k`, `s7 -= k`) past field `f`, the tuple state
kept, the first `f + 1` fields read (`hv`). -/
theorem tup_adv {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hks : slotsKept d l tupSlots = true) (h22 : l.S.reg 22 = advSym)
    (h23 : l.S.reg 23 = lenSym) {Xl : List (Word × Nat)} (hX : BlkKept Xl m m')
    {c h p n j ht pt q k b f : Nat}
    (hc : TupC σ m Xl c h p n j ht pt) (r22 : m.reg 22 = σ.inp + w (c + h + j + ht + q))
    (r23 : m.reg 23 = w (pt - q)) (hkv : (Sym.init 0 760 8).eval (envOf d.shape σ m) = w k)
    (hqk : q + k ≤ pt) (hpt : pt < 2 ^ 64) (hb : b ≤ q + k) (hfk : f + 1 ≤ q + k)
    (hsf : skip (f + 1) (tupPay σ c h p j ht pt) = some (q + k))
    (hok : TupOk (tupPay σ c h p j ht pt) (f + 1))
    (hv : TupV σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) (f + 1) false) :
    AuthTup σ m' Xl b (f + 1) false := by
  have e22 := adv_reg C (by decide) h22 r22 hkv
  have e23 := len_reg C (by decide) h23 r23 hkv (by omega) (by omega)
  refine tup_of (tupC_keep C hks hX hc) hb hfk hqk ?_ ?_ hsf hok (fun h => absurd h (by decide)) hv
  · rw [show (22 : Fin 32) = Fin.ofNat 32 22 from rfl, e22, Nat.add_assoc]
  · rw [show (23 : Fin 32) = Fin.ofNat 32 23 from rfl, e23, Nat.sub_sub]

/-! ## A field's `decodeItem` return -/

/-- At a field's return site whose `SiteX` is `AuthTup b f false ∧ P` with the field cursor as the
input: the live list, the tuple state and the outcome on the field cursor's slice. -/
theorem tup_ret {i b f : Nat} {P : Sig → Machine → Prop} {σ : Sig} {m : Machine}
    (hne : (table[i]!).pc ≠ entry) (hpl : (table[i]!).plain = false)
    (hkd : (siteAt i).kind = .f2) (hSF : (siteAt i).kind.SiteFine (siteAt i) = true)
    (h10 : regFr (siteAt i) 10 = some 0x2e0) (ha : (siteAt i).arms = [4])
    (hsx : ∀ mc Xl, SiteX (table[i]!).pc σ mc Xl →
      AuthTup σ mc Xl b f false ∧ P σ mc ∧ mc.reg 11 = mc.reg 22 ∧ mc.reg 12 = mc.reg 23)
    (hP : ∀ mc, (∀ o, o + 8 ≤ 0x2e0 → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8) →
      P σ mc → P σ m)
    (hA : (mkCut (table[i]!)).A σ m) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[i]!) σ m Xo ∧
    ∃ c h p n j ht pt q before, TupC σ m Xl c h p n j ht pt ∧ b ≤ q ∧ f ≤ q ∧ q ≤ pt ∧
      m.reg 22 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 23 = w (pt - q) ∧ P σ m ∧
      c + h + p ≤ σ.len ∧ j ≤ p ∧ PreAt img σ.A σ.g σ.m ∧ σ.t = 4 ∧
      skip f (tupPay σ c h p j ht pt) = some q ∧ TupOk (tupPay σ c h p j ht pt) f ∧
      BytesAt m (σ.fr + w 0x2e0) (F2.result40 (σ.inp + w (c + h + j + ht + q))
        ((σ.payload.drop (c + h + j + ht + q)).take (pt - q)) before) ∧
      TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f false := by
  obtain ⟨mc, L, Xo, Xl, hsx', hlive, hsh, hX, harm, hpre, hk, e22, e23, hout⟩ :=
    f2_ret hne hpl hkd hSF h10 (by decide) hA
  obtain ⟨ht, hPm, a11, a12⟩ := hsx mc Xl hsx'
  obtain ⟨c, h, p, n, j, ht, pt, q, hc, hbq, hfq, hqp, r22, r23, hsf, hok, -, hv⟩ := of_tup ht
  have h4 : σ.t = 4 := arm4 harm ha
  have hc' := tupC_mono (fun o ho => hk o (by
    simp only [tupSlots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)) hX hc
  obtain ⟨ho, -, -, -, hle, -⟩ := hc
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 ho
  obtain ⟨before, hres⟩ := hout _ _ (a11.trans r22) (a12.trans r23) (by omega)
  exact ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, before, hc', hbq, hfq, hqp, e22.trans r22,
    e23.trans r23, hP mc hk hPm, hcl, hjp, hpre, h4, hsf, hok, hres,
    tupV_done (fun o ho => hk o (by have := vSlots_le ho; omega)) hv⟩

/-- At a field's return site (`tup_ret`) with no error, not a list, and a payload length `tupLen`
accepts (`hlen`): the tuple state, the field's payload length `p0` and consumed length `h' + p0`
(within the tuple), its payload at `X + h'` (`X` the field cursor) when nonempty, and field `f`
checked. -/
theorem tup_field {i b f : Nat} {P : Sig → Machine → Prop} {σ : Sig} {m : Machine}
    (hne : (table[i]!).pc ≠ entry) (hpl : (table[i]!).plain = false)
    (hkd : (siteAt i).kind = .f2) (hSF : (siteAt i).kind.SiteFine (siteAt i) = true)
    (h10 : regFr (siteAt i) 10 = some 0x2e0) (ha : (siteAt i).arms = [4])
    (hsx : ∀ mc Xl, SiteX (table[i]!).pc σ mc Xl →
      AuthTup σ mc Xl b f false ∧ P σ mc ∧ mc.reg 11 = mc.reg 22 ∧ mc.reg 12 = mc.reg 23)
    (hP : ∀ mc, (∀ o, o + 8 ≤ 0x2e0 → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8) →
      P σ mc → P σ m)
    (hA : (mkCut (table[i]!)).A σ m) (hav : Avail σ m)
    (herr : (Sym.init 0 768 2).eval (envOf (table[i]!).shape σ m) = 0)
    (hnl : (isL 0x2e0).eval (envOf (table[i]!).shape σ m) = 0)
    (hlen : ∀ p0, p0 < 2 ^ 64 → (Sym.init 0 744 8).eval (envOf (table[i]!).shape σ m) = w p0 →
      tupLen f p0) :
    ∃ L Xo Xl, Live σ m L (Xo ++ Xl) ∧ SrcHeap (table[i]!) σ m Xo ∧
    ∃ c h p n j ht pt q h' p0, TupC σ m Xl c h p n j ht pt ∧ b ≤ q ∧ f ≤ q ∧ q ≤ pt ∧
      m.reg 22 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 23 = w (pt - q) ∧ P σ m ∧
      c + h + j + ht + pt ≤ σ.len ∧
      (Sym.init 0 744 8).eval (envOf (table[i]!).shape σ m) = w p0 ∧ tupLen f p0 ∧
      (Sym.init 0 760 8).eval (envOf (table[i]!).shape σ m) = w (h' + p0) ∧ 1 ≤ h' + p0 ∧
      q + (h' + p0) ≤ pt ∧
      (p0 ≠ 0 → TX.wordAt m (σ.fr + w 0x2e0) = σ.inp + w (c + h + j + ht + q + h')) ∧
      (h' = 0 → p0 = 1) ∧ skip f (tupPay σ c h p j ht pt) = some q ∧
      skip (f + 1) (tupPay σ c h p j ht pt) = some (q + (h' + p0)) ∧
      TupOk (tupPay σ c h p j ht pt) (f + 1) ∧
      TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f false ∧
      (tupFld (tupPay σ c h p j ht pt) f).1 = q + h' ∧
      (tupFld (tupPay σ c h p j ht pt) f).2.length = p0 ∧
      (p0 = 0 → (tupFld (tupPay σ c h p j ht pt) f).2 = []) ∧
      (tupFld (tupPay σ c h p j ht pt) f).2 =
        (σ.payload.drop (c + h + j + ht + q + h')).take p0 := by
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, before, hC, hbq, hfq, hqp, r22, r23, hPm,
    hcl, hjp, hpre, h4, hsf, hok, hres, hv⟩ := tup_ret hne hpl hkd hSF h10 ha hsx hP hA
  have hlen' := payload_len hpre
  obtain ⟨ho, -, -, hd, hle, -⟩ := id hC
  have hqp' : q < pt := by
    have hne := res_ok (ko := 0x2e0) (sh := (table[i]!).shape) (by decide) hres herr
    refine Nat.lt_of_not_le fun hh' => hne ?_
    rw [show pt - q = 0 by omega]
    simp [F2.decode]
  have hjp' : j < p := by
    have := decode_ne_nil hd
    simp only [List.length_take, List.length_drop] at this
    omega
  have hf := field_fits hpre h4 ho.1 ho.2.1 (by have := ho.2.2.1; omega)
    (by rw [List.length_drop, hlen']; omega) hd hle hsf (by omega)
  rw [tupPay_drop hle] at hf
  obtain ⟨h', p0, hd', hP0, hK, h1, hkn, h64, hW, hh0⟩ := field_dec hav hres hf herr hnl
  have hd'' : F2.decode ((tupPay σ c h p j ht pt).drop q) = .success false h' p0 := by
    rw [tupPay_drop hle]; exact hd'
  have hT := hlen p0 (by omega) hP0
  have hs' := skip_snoc hsf hd''
  rw [TX.itemConsumed, Nat.mod_eq_of_lt h64] at hs'
  have hlt : (tupPay σ c h p j ht pt).length = pt := by
    simp only [tupPay, TX.itemPayload, List.length_take, List.length_drop, List.length_drop]
    simp only [List.length_drop] at hlen'
    omega
  obtain ⟨hoff, hlenf⟩ := fld_of hsf hd'' (by rw [hlt]; omega)
  have hpay : (tupFld (tupPay σ c h p j ht pt) f).2 =
      (σ.payload.drop (c + h + j + ht + q + h')).take p0 := by
    rw [tupFld_of hsf hd'', TX.itemPayload, tupPay_drop hle, List.drop_take, List.take_take,
      List.drop_drop]
    show List.take _ _ = _
    rw [Nat.min_eq_left (by omega)]
  exact ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23, hPm,
    by omega, hP0, hT,
    hK, h1, by omega, hW, hh0, hsf, hs', tupOk_succ hok hsf hd'' hT, hv, hoff, hlenf,
    fun h0 => by subst h0; exact fld_nil hsf hd'', hpay⟩

/-- A `geu (lit B)` bound on the payload length word gives `tupLen f` when it accepts `≤ B`. -/
theorem len_geu {f B : Nat} {v : Word} (h : (!(BitVec.ofNat 64 B).ult v) = true) (hB : B < 2 ^ 64)
    (hf : ∀ p, p ≤ B → tupLen f p) : ∀ p0, p0 < 2 ^ 64 → v = w p0 → tupLen f p0 :=
  fun p0 hp e => by
    have := geu_le h hB
    rw [e] at this
    simp only [w, BitVec.toNat_ofNat] at this
    exact hf p0 (by omega)

/-! ## A field's `decodeItem` call -/

/-- The call of `decodeItem` returning to `table[i']!` (outcome at `fr + ko`) on `n` payload
bytes from `X`, with the return site's `SiteX` (for the live list's `Xl`) and the list term at
`0x68` kept: its index and budget. -/
theorem field_call {d : CutData} {l : Leaf} {i' : Nat} {σ : Sig} {m m' : Machine}
    (C : Ctx d l σ m m') (CF : CallFacts (siteAt i') (table[i']!).pc σ m')
    (hkd : (siteAt i').kind = .f2) (hSF : (siteAt i').kind.SiteFine (siteAt i') = true)
    {ko : Nat} (h10 : regFr (siteAt i') 10 = some ko) (h2 : regFr (siteAt i') 2 = some 0)
    (hko : ko + 40 + 104 ≤ frameBytes) (hko8 : ko % 8 = 0)
    {X n : Nat} (h11 : m'.reg 11 = σ.inp + w X) (h12 : m'.reg 12 = w n) (hXn : X + n ≤ σ.len)
    {L Xo Xl : List (Word × Nat)} (hlive : Live σ m' L (Xo ++ Xl)) (hsh : SrcHeap d σ m Xo)
    (hsx : SiteX (table[i']!).pc σ m' Xl)
    (hR : retLen d l (siteAt i') (table[i']!) = true)
    (hk : (Loc.slot 0x68).sym l.S = (Loc.slot 0x68).sym d.shape.S)
    (hko' : (siteAt i').kind.Keeps (siteAt i') 0x68 = true)
    (hlo : listLoc (budgetAt d.pc).2 = some (.slot 0x68))
    (h' : (budgetAt (table[i']!).pc).2 = .list (.slot 0x68))
    (hK : 75 + (budgetAt (table[i']!).pc).1 + (l.S.steps - d.shape.S.steps) ≤
      (budgetAt d.pc).1) :
    ∃ x, IdxT d σ m (siteAt i').kind (table[i']!).pc x m' ∧
      (IdxOk (siteAt i').kind (table[i']!).pc σ x m' → ∀ m'',
        (calleeOf (siteAt i').kind).Post σ x m' m'' →
        (siteAt i').kind.bound + budgetOf (table[i']!) σ m'' +
          (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m) := by
  have hsp : m'.reg 2 = σ.fr + w 0 := CF.shape.1 _ (lookup_mem (regFr_spec h2)) _ rfl
  have hout : m'.reg 10 = σ.fr + w ko := CF.shape.1 _ (lookup_mem (regFr_spec h10)) _ rfl
  have hf2 : F2.PreAt img m' := f2_pre_cur CF.common hsp hout hko hko8 h11 h12 hXn CF.aligned
  have hidxT : IdxT d σ m (siteAt i').kind (table[i']!).pc ([], [], ⟨[], []⟩) m' := by
    refine ⟨?_, L, Xo, Xl, hlive, ?_, hsx, .inl hsh⟩ <;> rw [hkd]
    · exact hf2
    · trivial
  refine ⟨_, hidxT, fun hidx m'' hpost => ?_⟩
  have hfld := CF.fields
  have hsite : SiteA (siteAt i') (table[i']!).pc σ ([], [], ⟨[], []⟩) m' :=
    ⟨CF.ra, CF.common, CF.shape, CF.arms, CF.rest, hidx, hfld, CF.chk⟩
  exact call_list_budget C hSF hsite hpost hR (by decide) hko' hk hlo h'
    (by rw [hkd]; exact hK)

/-! ## A byte loop's entry -/

/-- Into a byte loop (`.beL 10 11 (.slot 0x68)`) of at most `B` bytes from a cut whose budget is
the list term at `0x68`, kept. -/
theorem beL_budget {d d' : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hlen : restLen d' σ m' ≤ restLen d σ m) (hb : (budgetAt d.pc).2 = .list (.slot 0x68))
    (hb' : (budgetAt d'.pc).2 = .beL 10 11 (.slot 0x68))
    (hk : (Loc.slot 0x68).sym l.S = (Loc.slot 0x68).sym d.shape.S) {B : Nat}
    (hK : (budgetAt d'.pc).1 + 22 * B + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1)
    {c e : Nat} (h10 : m'.reg 10 = σ.inp + w c) (h11 : m'.reg 11 = σ.inp + w e) (hce : c ≤ e)
    (he : e ≤ c + B) (he64 : e < 2 ^ 64) :
    budgetOf d' σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m := by
  have hw := ctx_slot C (o := 0x68) (by decide) hk
  unfold budgetOf
  rw [hb, hb']
  simp only [innerOf, Loc.word]
  rw [show (Fin.ofNat 32 10 : Fin 32) = 10 from rfl, show (Fin.ofNat 32 11 : Fin 32) = 11 from rfl,
    h10, h11, sub_inp _ hce he64, hw]
  omega

/-! ## The tuple's `decodeItem` and the tuple a list -/

/-- `decodeItem` on the list cursor (`DTF+0x1fc4`, leaf 0): the count to `S-0x320`. -/
theorem DTF.leaf_1fc4_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[125]! (((DTF.plan img).leaves addr% DTF + 0x1fc4)[0]!) := by
  intro img
  refine leaf_call_x (table[125]!) (table[126]!) (siteAt 126) ((leavesAt addr% DTF + 0x1fc4)[0]!)
    F2.entry (by decide) (DTF.cut_1fc4 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hpre := C.F.common.2.1
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[125]!).pc = addr% DTF + 0x1fc4 by decide] at hx
  obtain ⟨c, h, p, n, j, ho, l78, hb⟩ : AuthLoop σ m Xl := by simpa [Extra, AuthExtra] using hx
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 ho
  have l50 : m'.load (σ.fr + w 0x50) 8 = some (w n) := by
    rw [ctx_word C (o := 0x50) (s := .init 0 0x78 8) (by decide) (by decide),
      src_init C (by decide) (by decide), wordAt_of_load l78]
  have r11 : m'.reg 11 = σ.inp + w (c + h + j) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1fc4)[0]!).S.reg 11 = .bin .add (.ptr 3 0) (.var 78) by decide,
      eval_ptr_var (by decide), show 8 * (78 - 64) = 0x70 from rfl, wordAt_of_load ho.2.2.2.1]
  have r12 : m'.reg 12 = w (p - j) := by
    rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1fc4)[0]!).S.reg 12 = .init 0 0x68 8 by decide,
      src_init C (by decide) (by decide), wordAt_of_load ho.2.2.2.2.1]
  have hpre' : AuthPre σ m' Xl :=
    ⟨c, h, p, n, j, authOut_mono (ctx_load C (by decide) (by decide))
      (ctx_load C (by decide) (by decide)) (ctx_load C (by decide) (by decide)) ho, l50,
      authBuf_mono (ctx_load C (by decide) (by decide)) (ctx_load C (by decide) (by decide))
        (ctx_blk C hlive) hb,
      r11, r12⟩
  have hsx : SiteX (table[126]!).pc σ m' Xl := by
    rw [show (table[126]!).pc = addr% DTF + 0x1fe0 by decide]
    simpa [SiteX, AuthSite] using hpre'
  exact field_call C CF (ko := 0x2b8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    r11 r12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide) (by decide) (by decide) rfl rfl
    (by decide)

/-- A list item's first byte is not `0x80`. -/
theorem decode_list_head {b : List Byte} {h p : Nat} (hd : F2.decode b = .success true h p) :
    b.head? ≠ some 128 := by
  cases b with
  | nil => simp [F2.decode] at hd
  | cons pre rest =>
    intro h128
    simp only [List.head?_cons, Option.some.injEq] at h128
    subst h128
    simp [F2.decode] at hd

/-- The tuple a list (`DTF+0x1fe0`, leaf 0): the field cursor at its payload, `decodeItem` on
its first field (chainId). -/
theorem DTF.leaf_1fe0_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[126]! (((DTF.plan img).leaves addr% DTF + 0x1fe0)[0]!) := by
  intro img
  refine leaf_call_x (table[126]!) (table[127]!) (siteAt 127) ((leavesAt addr% DTF + 0x1fe0)[0]!)
    F2.entry (by decide) (DTF.cut_1fe0 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hpre := C.F.common.2.1
  have hav := C.F.common.avail
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have hlen := payload_len hpre
  obtain ⟨mc, L, Xo, Xl, hsx', hlive, hsh, hX, -, -, hk, -, -, hout⟩ := f2_ret (i := 126) (ko := 0x2b8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  rw [show (table[126]!).pc = addr% DTF + 0x1fe0 by decide] at hsx'
  obtain ⟨c, h, p, n, j, ho, l50, hb, a11, a12⟩ : AuthPre σ mc Xl := by
    simpa [SiteX, AuthSite] using hsx'
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 ho
  obtain ⟨before, hres⟩ := hout _ _ a11 a12 (by omega)
  have herr := hc _ (show SBool.eq (.init 0 728 2) (.lit 0) ∈ _ by decide)
  have hlist := hc _ (show SBool.ne (.bin .and (.init 0 712 1) (.lit 1)) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq] at herr hlist
  have hne := res_ok (ko := 0x2b8) (by decide) hres herr
  cases hd : F2.decode ((σ.payload.drop (c + h + j)).take (p - j)) with
  | error => exact absurd hd hne
  | success l ht pt =>
  obtain ⟨hL', hP, hK, hW⟩ := res_words (sh := (table[126]!).shape) hav (by decide) hres hd
  have hl : l = true := by
    cases l
    · simp only [Bool.false_eq_true, if_false] at hL'
      exact absurd hL' hlist
    · rfl
  subst hl
  have hjp' : j < p := by
    refine Nat.lt_of_not_le fun hh => ?_
    rw [show p - j = 0 by omega] at hd
    simp [F2.decode] at hd
  have hf := auth_fits hpre h4 ho.1 ho.2.1 (by have := ho.2.2.1; omega)
    (by rw [List.length_drop, hlen]; omega)
  obtain ⟨-, hle, -⟩ := fits_bounds hf hd
  simp only [List.length_take, List.length_drop, hlen] at hle
  rw [if_neg (decode_list_head hd)] at hW
  -- the target's frame words and registers
  have e := kept_load C (os := [0x70, 0x68, 0x30, 0x58, 0x60, 0x50]) (by decide) (by decide)
  have E : ∀ o ∈ [0x70, 0x68, 0x30, 0x58, 0x60, 0x50],
      m'.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8 := fun o ho =>
    (e o ho).trans (hk o (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega))
  have l48 : m'.load (σ.fr + w 0x48) 8 = some (w (ht + pt)) := by
    rw [ctx_word C (o := 0x48) (s := .init 0 720 8) (by decide) (by decide)]
    exact congrArg some hK
  have hC : TupC σ m' Xl c h p n j ht pt :=
    ⟨authOut_mono (E _ (by decide)) (E _ (by decide)) (E _ (by decide)) ho,
      by rw [E _ (by decide)]; exact l50,
      authBuf_mono (E _ (by decide)) (E _ (by decide)) (blkKept_trans hX (ctx_blk C hlive)) hb,
      hd, by omega, l48⟩
  have r22 : m'.reg 22 = σ.inp + w (c + h + j + ht + 0) := by
    rw [show (22 : Fin 32) = Fin.ofNat 32 22 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1fe0)[0]!).S.reg 22 = .bin .add (.ptr 3 0) (.var 151) by decide,
      eval_ptr_var (by decide), show 8 * (151 - 64) = 0x2b8 from rfl, hW, Nat.add_zero]
    simp only [w]; rw [add_add_ofNat]
  have r23 : m'.reg 23 = w (pt - 0) := by
    rw [show (23 : Fin 32) = Fin.ofNat 32 23 from rfl, reg_eval C.hm' (by decide),
      show ((leavesAt addr% DTF + 0x1fe0)[0]!).S.reg 23 = .init 0 704 8 by decide, Nat.sub_zero]
    exact hP
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[127]!).pc σ m' Xl := by
    rw [show (table[127]!).pc = addr% DTF + 0x2020 by decide, siteX_tup0 (.inl rfl),
      show tupF addr% DTF + 0x2020 = 0 by decide]
    exact ⟨tup_of hC (Nat.le_refl 0) (Nat.le_refl 0) (Nat.zero_le _) r22 r23 rfl (tupOk_zero _)
      (fun h => absurd h (by decide)) (tupV_zero _ _ _ _), e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (e11.trans r22) (e12.trans r23) (by omega) (heap_leaf C hlive).1 hsh hsx
    (by decide) (by decide) (by decide) rfl rfl (by decide)

/-! ## The fields' values at the leaves -/

theorem fldV_eq {σ : Sig} {m : Machine} {tp : List Byte} {f : Nat} (hf1 : f ≠ 1) :
    FldV σ m tp f = LimbsAt σ m ((fldSlots f).map .slot) (be (tupFld tp f).2) := by
  unfold FldV; split
  · exact absurd rfl hf1
  · rfl

/-- An empty field `f` (chainId, nonce, yParity, r) read by the leaf: the values of the first
`f + 1` fields. -/
theorem tupV_empty {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {tp : List Byte} {base f : Nat} (hf1 : f ≠ 1) (hf4 : f ≤ 4)
    (hk : slotsSame d l (vSlots f) = true)
    (hz : (fldSlots f).all (fun o => decide (o + 8 ≤ frameBytes) && readConst l.S 0 o 8 == .lit 0)
      = true)
    (hv : TupV σ m tp base f false) (h0 : (tupFld tp f).2 = []) :
    TupV σ m' tp base (f + 1) false :=
  tupV_succ hf4 (tupV_done (ctx_slotsSame C hk) hv) (fldV_zero C hf1 h0 hz)

/-- A field's byte loop exits (cursor plus one at the end): the values of the first `f + 1`
fields. -/
theorem tupV_exit {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (hc : ∀ b ∈ l.conds, b.eval (envOf d.shape σ m) = true) {c hh p j ht pt f : Nat}
    (hf1 : f ≠ 1) (hf4 : f ≤ 4) (hk : slotsSame d l (vSlots f) = true)
    (hv : TupV σ m (tupPay σ c hh p j ht pt) (c + hh + j + ht) f true)
    {x : Sym} (hx : inpIdx d.shape.S 10 = some x)
    (heq : SBool.eq (.bin .add (.ptr 3 1) x) (d.shape.S.reg 11) ∈ l.conds)
    (hsh : shiftOk d.shape.S l.S (.initx 3 0 x 1 1) (accLocs f) ((fldSlots f).map .slot) = true) :
    TupV σ m' (tupPay σ c hh p j ht pt) (c + hh + j + ht) (f + 1) false := by
  refine tupV_succ hf4 (tupV_done (ctx_slotsSame C hk) hv) ?_
  rw [fldV_eq hf1]
  exact acc_exit C hc (hv.2.2.2.2.2 rfl) hx heq hsh

/-- The leaf zeroes the locations `ls`. -/
def zeroAt (l : Leaf) (ls : List Loc) : Bool := ls.all fun a => a.fine && a.sym l.S == .lit 0

/-- Into field `f`'s byte loop: the cursor at its payload, no bytes read yet. -/
theorem acc_init {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    {tp : List Byte} {base f : Nat} (hz : zeroAt l (accLocs f) = true)
    (hpos : 0 < (tupFld tp f).2.length)
    (r10 : m'.reg 10 = σ.inp + w (base + (tupFld tp f).1))
    (r11 : m'.reg 11 = σ.inp + w (base + (tupFld tp f).1 + (tupFld tp f).2.length)) :
    AccAt σ m' tp base f := by
  refine ⟨0, hpos, by rw [r10, Nat.add_zero], r11, fun i hi => ?_⟩
  have hm := List.all_eq_true.mp hz _ (List.getElem_mem hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rw [loc_word_eval C.wf' C.hm' C.hS' hm.1, hm.2]
  simp [limb, be, F2.bigEndian, w, Sym.eval]

/-! ## A field's return -/

theorem p0_zero {e : Word} {p0 : Nat} (hP : e = w p0) (hz : e = 0) (hp : p0 < 2 ^ 64) : p0 = 0 := by
  rw [hP] at hz
  have := congrArg BitVec.toNat hz
  simp only [w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at this
  simpa using this

/-- chainId empty (`DTF+0x2020`, leaf 0): the cursor past it, `decodeItem` on the address. -/
theorem DTF.leaf_2020_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[127]! (((DTF.plan img).leaves addr% DTF + 0x2020)[0]!) := by
  intro img
  refine leaf_call_x (table[127]!) (table[129]!) (siteAt 129) ((leavesAt addr% DTF + 0x2020)[0]!)
    F2.entry (by decide) (DTF.cut_2020 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 32) (.init 0 744 8) ∈ _ by decide)
  have hz0 := hc _ (show SBool.eq (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl hge hz0
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, -, hfq, hqp, r22, r23, -, hcl,
    hP0,
    -, hkv, hk1, hqk,
    -, -, -, hsf, hok, hv, -, -, hnil, -⟩ := tup_field (i := 127) (f := 0) (P := fun _ _ => True)
      (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[127]!).pc = addr% DTF + 0x2020 by decide, siteX_tup0 (.inl rfl),
          show tupF addr% DTF + 0x2020 = 0 by decide] at hs
        exact ⟨hs.1, trivial, hs.2⟩)
      (fun _ _ _ => trivial) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hv' := tupV_empty C (f := 0) (by decide) (by decide) (by decide) (by decide) hv
    (hnil (p0_zero hP0 hz0 (by omega)))
  have ht' := tup_adv C (b := 0) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (Nat.zero_le _) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[129]!).pc σ m' Xl := by
    rw [show (table[129]!).pc = addr% DTF + 0x20f4 by decide, siteX_tup0 (.inr rfl),
      show tupF addr% DTF + 0x20f4 = 0 + 1 by decide]
    exact ⟨ht', e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- The address (`DTF+0x20f4`, leaf 0): 20 bytes, its pointer to `S-0x2f8`, the cursor past it,
`decodeItem` on the nonce. -/
theorem DTF.leaf_20f4_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[129]! (((DTF.plan img).leaves addr% DTF + 0x20f4)[0]!) := by
  intro img
  refine leaf_call_x (table[129]!) (table[130]!) (siteAt 130) ((leavesAt addr% DTF + 0x20f4)[0]!)
    F2.entry (by decide) (DTF.cut_20f4 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have h20 := hc _ (show SBool.eq (.init 0 744 8) (.lit 20) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl h20
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, -, hfq, hqp, r22, r23, -, hcl,
    -,
    hp20, hkv, -,
    hqk, hW, hh0, -, hsf, hok, hv, -, -, -, hpay⟩ := tup_field (i := 129) (f := 1)
      (P := fun _ _ => True) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[129]!).pc = addr% DTF + 0x20f4 by decide, siteX_tup0 (.inr rfl),
          show tupF addr% DTF + 0x20f4 = 1 by decide] at hs
        exact ⟨hs.1, trivial, hs.2⟩)
      (fun _ _ _ => trivial) hA C.F.common.avail herr hnl
      (fun p0 hp e => by
        rw [h20] at e
        have := congrArg BitVec.toNat e
        simp only [w, BitVec.toNat_ofNat] at this
        simp only [tupLen, if_true]; omega)
  have hp20' : p0 = 20 := by simpa [tupLen] using hp20
  subst hp20'
  have hh1 : 1 ≤ h' := by
    rcases Nat.eq_zero_or_pos h' with h0 | h0
    · have := hh0 h0; omega
    · exact h0
  have hW' := hW (by decide)
  have l78 : m'.load (σ.fr + w 0x78) 8 = some (σ.inp + w (c + h + j + ht + q + h')) := by
    rw [ctx_word C (o := 0x78) (s := .bin .add (.ptr 3 0) (.var 156)) (by decide) (by decide),
      eval_ptr_var (by decide), show 8 * (156 - 64) = 0x2e0 from rfl, hW']
  have hv' : TupV σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) 2 false :=
    tupV_succ (f := 1) (by decide) (tupV_done (ctx_slotsSame C (os := vSlots 1) (by decide)) hv)
      ⟨_, l78, hpay.symm⟩
  have ht' := tup_adv C (b := 21) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (by omega) (by omega) hsf hok hv'
  have hadd : AddrOk σ m' := ⟨_, l78, by omega⟩
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[130]!).pc σ m' Xl := by
    rw [show (table[130]!).pc = addr% DTF + 0x2148 by decide, siteX_tup21 (.inl rfl),
      show tupF addr% DTF + 0x2148 = 1 + 1 by decide]
    exact ⟨ht', hadd, e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- `AddrOk` survives a call below the outcome slot. -/
theorem addr_low {σ : Sig} {m mc : Machine}
    (hk : ∀ o, o + 8 ≤ 0x2e0 → m.load (σ.fr + w o) 8 = mc.load (σ.fr + w o) 8)
    (ha : AddrOk σ mc) : AddrOk σ m := by
  obtain ⟨a, la, hle⟩ := ha
  exact ⟨a, (hk 0x78 (by decide)).trans la, hle⟩

/-- nonce empty (`DTF+0x2148`, leaf 0): the cursor past it, `decodeItem` on yParity. -/
theorem DTF.leaf_2148_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[130]! (((DTF.plan img).leaves addr% DTF + 0x2148)[0]!) := by
  intro img
  refine leaf_call_x (table[130]!) (table[132]!) (siteAt 132) ((leavesAt addr% DTF + 0x2148)[0]!)
    F2.entry (by decide) (DTF.cut_2148 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 8) (.init 0 744 8) ∈ _ by decide)
  have hz0 := hc _ (show SBool.eq (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl hge hz0
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd,
    hcl, hP0, -, hkv, -,
    hqk, -, -, -, hsf, hok, hv, -, -, hnil, -⟩ := tup_field (i := 130) (f := 2) (P := AddrOk)
      (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[130]!).pc = addr% DTF + 0x2148 by decide, siteX_tup21 (.inl rfl),
          show tupF addr% DTF + 0x2148 = 2 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hv' := tupV_empty C (f := 2) (by decide) (by decide) (by decide) (by decide) hv
    (hnil (p0_zero hP0 hz0 (by omega)))
  have ht' := tup_adv C (b := 21) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (by omega) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[132]!).pc σ m' Xl := by
    rw [show (table[132]!).pc = addr% DTF + 0x21c8 by decide, siteX_tup21 (.inr (.inl rfl)),
      show tupF addr% DTF + 0x21c8 = 2 + 1 by decide]
    exact ⟨ht', addr_keep C (regs := false) (by decide) hadd, e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- yParity empty (`DTF+0x21c8`, leaf 0): the cursor past it, `decodeItem` on r. -/
theorem DTF.leaf_21c8_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[132]! (((DTF.plan img).leaves addr% DTF + 0x21c8)[0]!) := by
  intro img
  refine leaf_call_x (table[132]!) (table[134]!) (siteAt 134) ((leavesAt addr% DTF + 0x21c8)[0]!)
    F2.entry (by decide) (DTF.cut_21c8 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 8) (.init 0 744 8) ∈ _ by decide)
  have hz0 := hc _ (show SBool.eq (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl hge hz0
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd,
    hcl, hP0, -, hkv, -,
    hqk, -, -, -, hsf, hok, hv, -, -, hnil, -⟩ := tup_field (i := 132) (f := 3) (P := AddrOk)
      (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[132]!).pc = addr% DTF + 0x21c8 by decide, siteX_tup21 (.inr (.inl rfl)),
          show tupF addr% DTF + 0x21c8 = 3 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hv' := tupV_empty C (f := 3) (by decide) (by decide) (by decide) (by decide) hv
    (hnil (p0_zero hP0 hz0 (by omega)))
  have ht' := tup_adv C (b := 21) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (by omega) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[134]!).pc σ m' Xl := by
    rw [show (table[134]!).pc = addr% DTF + 0x2248 by decide, siteX_tup21 (.inr (.inr rfl)),
      show tupF addr% DTF + 0x2248 = 3 + 1 by decide]
    exact ⟨ht', addr_keep C (regs := false) (by decide) hadd, e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- r empty (`DTF+0x2248`, leaf 0): the tuple consumed (`AuthEnd`), `decodeItem` on s at the
cursor past r. -/
theorem DTF.leaf_2248_0 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[134]! (((DTF.plan img).leaves addr% DTF + 0x2248)[0]!) := by
  intro img
  refine leaf_call_x (table[134]!) (table[136]!) (siteAt 136) ((leavesAt addr% DTF + 0x2248)[0]!)
    F2.entry (by decide) (DTF.cut_2248 img) (by decide) (by decide) (by decide) rfl rfl
    (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 32) (.init 0 744 8) ∈ _ by decide)
  have hz0 := hc _ (show SBool.eq (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, Sym.eval_lit] at herr hnl hge hz0
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd,
    hcl, hP0, -, hkv, hk1,
    hqk, -, -, -, hsf, hok, hv, -, -, hnil, -⟩ := tup_field (i := 134) (f := 4) (P := AddrOk)
      (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[134]!).pc = addr% DTF + 0x2248 by decide, siteX_tup21 (.inr (.inr rfl)),
          show tupF addr% DTF + 0x2248 = 4 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hv' := tupV_empty C (f := 4) (by decide) (by decide) (by decide) (by decide) hv
    (hnil (p0_zero hP0 hz0 (by omega)))
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have he : AuthEnd σ m' Xl 5 true false := end_of C.F.common.2.1 (arm4 C.F.arms (by decide))
    (tupC_keep C (by decide) (ctx_blk C hlive) hC) (by omega)
    (addr_keep C (regs := false) (by decide) hadd)
    (by omega) hqk hsf hok hv' (by rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, a11,
      Nat.add_assoc]) (by rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, a12, Nat.sub_sub])
  have hsx : SiteX (table[136]!).pc σ m' Xl := by
    rw [show (table[136]!).pc = addr% DTF + 0x2314 by decide, siteX_end]
    exact he
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-! ## Into a field's byte loop -/

/-- A field's nonempty payload at `X + h'` (`p0 ≤ B` bytes) as the byte loop's cursor and end
(`a0`, `a1`): the loop head's `CurOk` and budget. -/
theorem loop_entry {d d' : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h10 : l.S.reg 10 = .bin .add (.ptr 3 0) (.var 156))
    (h11 : l.S.reg 11 = .bin .add (.bin .add (.ptr 3 0) (.var 156)) (.init 0 744 8))
    (hlen : restLen d' σ m' ≤ restLen d σ m) (hb : (budgetAt d.pc).2 = .list (.slot 0x68))
    (hb' : (budgetAt d'.pc).2 = .beL 10 11 (.slot 0x68))
    (hk : (Loc.slot 0x68).sym l.S = (Loc.slot 0x68).sym d.shape.S) {B : Nat} (hB32 : B ≤ 32)
    (hK : (budgetAt d'.pc).1 + 22 * B + (l.S.steps - d.shape.S.steps) ≤ (budgetAt d.pc).1)
    {X h' p0 : Nat} (hP0 : (Sym.init 0 744 8).eval (envOf d.shape σ m) = w p0) (hp0 : p0 ≠ 0)
    (hB : p0 ≤ B) (hW : TX.wordAt m (σ.fr + w 0x2e0) = σ.inp + w (X + h'))
    (hle : X + h' + p0 ≤ σ.len) :
    CurOk σ m' (budgetAt d'.pc).2 ∧
      budgetOf d' σ m' + (l.S.steps - d.shape.S.steps) ≤ budgetOf d σ m ∧
      m'.reg 10 = σ.inp + w (X + h') ∧ m'.reg 11 = σ.inp + w (X + h' + p0) := by
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have r10 : m'.reg 10 = σ.inp + w (X + h') := by
    rw [show (10 : Fin 32) = Fin.ofNat 32 10 from rfl, reg_eval C.hm' (by decide), h10,
      eval_ptr_var (by decide), show 8 * (156 - 64) = 0x2e0 from rfl, hW]
  have r11 : m'.reg 11 = σ.inp + w (X + h' + p0) := by
    rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, reg_eval C.hm' (by decide), h11]
    have e := eval_ptr_var (sh := d.shape) (σ := σ) (m := m) (show 64 ≤ 156 by decide)
    simp only [Sym.eval_bin, BinOp.eval] at e
    simp only [Sym.eval_bin, BinOp.eval, hP0]
    rw [e, show 8 * (156 - 64) = 0x2e0 from rfl, hW]
    simp only [w]; rw [add_add_ofNat]
  refine ⟨?_, beL_budget C hlen hb hb' hk hK r10 r11 (by omega) (by omega) (by omega), r10, r11⟩
  rw [hb']
  exact ⟨X + h', X + h' + p0, r10, r11, by omega, hle, by omega⟩


/-- chainId nonempty (`DTF+0x2020`, leaf 1): into its byte loop (`DTF+0x2068`). -/
theorem DTF.leaf_2020_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[127]! (((DTF.plan img).leaves addr% DTF + 0x2020)[1]!) := by
  intro img
  refine leaf_at_x (table[127]!) (table[128]!) ((leavesAt addr% DTF + 0x2020)[1]!) (by decide)
    (DTF.cut_2020 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 32) (.init 0 744 8) ∈ _ by decide)
  have hne := hc _ (show SBool.ne (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq, Sym.eval_lit] at herr hnl hge hne
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23, -,
    hcl,
    hP0, hT, hkv,
    hk1, hqk, hW, -, hsf0, hsf, hok, hv, hoff, hlenf, -, -⟩ := tup_field (i := 127) (f := 0)
      (P := fun _ _ => True) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[127]!).pc = addr% DTF + 0x2020 by decide, siteX_tup0 (.inl rfl),
          show tupF addr% DTF + 0x2020 = 0 by decide] at hs
        exact ⟨hs.1, trivial, hs.2⟩)
      (fun _ _ _ => trivial) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hp0' : p0 ≠ 0 := fun h0 => hne (by rw [hP0, h0])
  have hpB : p0 ≤ 32 := by simpa [tupLen] using hT
  have e22 := ctx_reg C (i := 22) (i' := 22) (by decide) (by decide) (by decide)
  have e23 := ctx_reg C (i := 23) (i' := 23) (by decide) (by decide) (by decide)
  have l2f8 : m'.load (σ.fr + w 0x2f8) 8 = some (w (h' + p0)) := by
    rw [ctx_word C (o := 0x2f8) (s := .init 0 760 8) (by decide) (by decide)]
    exact congrArg some hkv
  obtain ⟨hcur, hbud, r10, r11⟩ := loop_entry (d' := table[128]!) C (by decide) (by decide)
    (lenFrom_sound C (rs' := (table[128]!).rest) (by decide)) rfl rfl (by decide) (B := 32)
    (by decide) (by decide) hP0 hp0' hpB (hW hp0') (by omega)
  have hacc : AccAt σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) 0 :=
    acc_init C (by decide) (by rw [hlenf]; omega) (by rw [r10, hoff, ← Nat.add_assoc])
      (by rw [r11, hoff, hlenf, ← Nat.add_assoc])
  have ht' : AuthTup σ m' Xl 0 0 true := tup_of (tupC_keep C (by decide) (ctx_blk C hlive) hC)
    hbq hfq hqp (e22.trans r22) (e23.trans r23) hsf0 (tupOk_mono hok (by omega))
    (fun _ => ⟨hok, _, l2f8, hk1, hqk, hsf⟩)
    (tupV_acc (tupV_done (ctx_slotsSame C (os := vSlots 0) (by decide)) hv) hacc)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩, hcur, hbud⟩
  rw [show (table[128]!).pc = addr% DTF + 0x2068 by decide]
  simpa [Extra, AuthExtra] using ht'

/-- nonce nonempty (`DTF+0x2148`, leaf 1): into its byte loop (`DTF+0x2184`). -/
theorem DTF.leaf_2148_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[130]! (((DTF.plan img).leaves addr% DTF + 0x2148)[1]!) := by
  intro img
  refine leaf_at_x (table[130]!) (table[131]!) ((leavesAt addr% DTF + 0x2148)[1]!) (by decide)
    (DTF.cut_2148 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 8) (.init 0 744 8) ∈ _ by decide)
  have hne := hc _ (show SBool.ne (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq, Sym.eval_lit] at herr hnl hge hne
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd, hcl,
    hP0, hT, hkv,
    hk1, hqk, hW, -, hsf0, hsf, hok, hv, hoff, hlenf, -, -⟩ := tup_field (i := 130) (f := 2)
      (P := AddrOk) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[130]!).pc = addr% DTF + 0x2148 by decide, siteX_tup21 (.inl rfl),
          show tupF addr% DTF + 0x2148 = 2 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hp0' : p0 ≠ 0 := fun h0 => hne (by rw [hP0, h0])
  have hpB : p0 ≤ 8 := by simpa [tupLen] using hT
  have e22 := ctx_reg C (i := 22) (i' := 22) (by decide) (by decide) (by decide)
  have e23 := ctx_reg C (i := 23) (i' := 23) (by decide) (by decide) (by decide)
  have l2f8 : m'.load (σ.fr + w 0x2f8) 8 = some (w (h' + p0)) := by
    rw [ctx_word C (o := 0x2f8) (s := .init 0 760 8) (by decide) (by decide)]
    exact congrArg some hkv
  obtain ⟨hcur, hbud, r10, r11⟩ := loop_entry (d' := table[131]!) C (by decide) (by decide)
    (lenFrom_sound C (rs' := (table[131]!).rest) (by decide)) rfl rfl (by decide) (B := 8)
    (by decide) (by decide) hP0 hp0' hpB (hW hp0') (by omega)
  have hacc : AccAt σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) 2 :=
    acc_init C (by decide) (by rw [hlenf]; omega) (by rw [r10, hoff, ← Nat.add_assoc])
      (by rw [r11, hoff, hlenf, ← Nat.add_assoc])
  have ht' : AuthTup σ m' Xl 21 2 true := tup_of (tupC_keep C (by decide) (ctx_blk C hlive) hC)
    hbq hfq hqp (e22.trans r22) (e23.trans r23) hsf0 (tupOk_mono hok (by omega))
    (fun _ => ⟨hok, _, l2f8, hk1, hqk, hsf⟩)
    (tupV_acc (tupV_done (ctx_slotsSame C (os := vSlots 2) (by decide)) hv) hacc)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩, hcur, hbud⟩
  rw [show (table[131]!).pc = addr% DTF + 0x2184 by decide]
  simpa [Extra, AuthExtra, tupF] using
    (⟨ht', addr_keep C (regs := false) (by decide) hadd⟩ : AuthTup σ m' Xl 21 2 true ∧ AddrOk σ m')

/-- yParity nonempty (`DTF+0x21c8`, leaf 1): into its byte loop (`DTF+0x2204`). -/
theorem DTF.leaf_21c8_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[132]! (((DTF.plan img).leaves addr% DTF + 0x21c8)[1]!) := by
  intro img
  refine leaf_at_x (table[132]!) (table[133]!) ((leavesAt addr% DTF + 0x21c8)[1]!) (by decide)
    (DTF.cut_21c8 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 8) (.init 0 744 8) ∈ _ by decide)
  have hne := hc _ (show SBool.ne (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq, Sym.eval_lit] at herr hnl hge hne
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd, hcl,
    hP0, hT, hkv,
    hk1, hqk, hW, -, hsf0, hsf, hok, hv, hoff, hlenf, -, -⟩ := tup_field (i := 132) (f := 3)
      (P := AddrOk) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[132]!).pc = addr% DTF + 0x21c8 by decide, siteX_tup21 (.inr (.inl rfl)),
          show tupF addr% DTF + 0x21c8 = 3 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hp0' : p0 ≠ 0 := fun h0 => hne (by rw [hP0, h0])
  have hpB : p0 ≤ 8 := by simpa [tupLen] using hT
  have e22 := ctx_reg C (i := 22) (i' := 22) (by decide) (by decide) (by decide)
  have e23 := ctx_reg C (i := 23) (i' := 23) (by decide) (by decide) (by decide)
  have l2f8 : m'.load (σ.fr + w 0x2f8) 8 = some (w (h' + p0)) := by
    rw [ctx_word C (o := 0x2f8) (s := .init 0 760 8) (by decide) (by decide)]
    exact congrArg some hkv
  obtain ⟨hcur, hbud, r10, r11⟩ := loop_entry (d' := table[133]!) C (by decide) (by decide)
    (lenFrom_sound C (rs' := (table[133]!).rest) (by decide)) rfl rfl (by decide) (B := 8)
    (by decide) (by decide) hP0 hp0' hpB (hW hp0') (by omega)
  have hacc : AccAt σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) 3 :=
    acc_init C (by decide) (by rw [hlenf]; omega) (by rw [r10, hoff, ← Nat.add_assoc])
      (by rw [r11, hoff, hlenf, ← Nat.add_assoc])
  have ht' : AuthTup σ m' Xl 21 3 true := tup_of (tupC_keep C (by decide) (ctx_blk C hlive) hC)
    hbq hfq hqp (e22.trans r22) (e23.trans r23) hsf0 (tupOk_mono hok (by omega))
    (fun _ => ⟨hok, _, l2f8, hk1, hqk, hsf⟩)
    (tupV_acc (tupV_done (ctx_slotsSame C (os := vSlots 3) (by decide)) hv) hacc)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩, hcur, hbud⟩
  rw [show (table[133]!).pc = addr% DTF + 0x2204 by decide]
  simpa [Extra, AuthExtra, tupF] using
    (⟨ht', addr_keep C (regs := false) (by decide) hadd⟩ : AuthTup σ m' Xl 21 3 true ∧ AddrOk σ m')

/-- r nonempty (`DTF+0x2248`, leaf 1): into its byte loop (`DTF+0x2290`). -/
theorem DTF.leaf_2248_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[134]! (((DTF.plan img).leaves addr% DTF + 0x2248)[1]!) := by
  intro img
  refine leaf_at_x (table[134]!) (table[135]!) ((leavesAt addr% DTF + 0x2248)[1]!) (by decide)
    (DTF.cut_2248 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 32) (.init 0 744 8) ∈ _ by decide)
  have hne := hc _ (show SBool.ne (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq, Sym.eval_lit] at herr hnl hge hne
  obtain ⟨L, Xo, Xl, hlive, hsh, c, h, p, n, j, ht, pt, q, h', p0, hC, hbq, hfq, hqp, r22, r23,
    hadd, hcl,
    hP0, hT, hkv,
    hk1, hqk, hW, -, hsf0, hsf, hok, hv, hoff, hlenf, -, -⟩ := tup_field (i := 134) (f := 4)
      (P := AddrOk) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun mc Xl hs => by
        rw [show (table[134]!).pc = addr% DTF + 0x2248 by decide, siteX_tup21 (.inr (.inr rfl)),
          show tupF addr% DTF + 0x2248 = 4 by decide] at hs
        exact hs)
      (fun _ hk ha => addr_low hk ha) hA C.F.common.avail herr hnl
      (len_geu hge (by decide) fun p hp => by simp [tupLen]; omega)
  have hp0' : p0 ≠ 0 := fun h0 => hne (by rw [hP0, h0])
  have hpB : p0 ≤ 32 := by simpa [tupLen] using hT
  have e22 := ctx_reg C (i := 22) (i' := 22) (by decide) (by decide) (by decide)
  have e23 := ctx_reg C (i := 23) (i' := 23) (by decide) (by decide) (by decide)
  have l2f8 : m'.load (σ.fr + w 0x2f8) 8 = some (w (h' + p0)) := by
    rw [ctx_word C (o := 0x2f8) (s := .init 0 760 8) (by decide) (by decide)]
    exact congrArg some hkv
  obtain ⟨hcur, hbud, r10, r11⟩ := loop_entry (d' := table[135]!) C (by decide) (by decide)
    (lenFrom_sound C (rs' := (table[135]!).rest) (by decide)) rfl rfl (by decide) (B := 32)
    (by decide) (by decide) hP0 hp0' hpB (hW hp0') (by omega)
  have hacc : AccAt σ m' (tupPay σ c h p j ht pt) (c + h + j + ht) 4 :=
    acc_init C (by decide) (by rw [hlenf]; omega) (by rw [r10, hoff, ← Nat.add_assoc])
      (by rw [r11, hoff, hlenf, ← Nat.add_assoc])
  have ht' : AuthTup σ m' Xl 21 4 true := tup_of (tupC_keep C (by decide) (ctx_blk C hlive) hC)
    hbq hfq hqp (e22.trans r22) (e23.trans r23) hsf0 (tupOk_mono hok (by omega))
    (fun _ => ⟨hok, _, l2f8, hk1, hqk, hsf⟩)
    (tupV_acc (tupV_done (ctx_slotsSame C (os := vSlots 4) (by decide)) hv) hacc)
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩, hcur, hbud⟩
  rw [show (table[135]!).pc = addr% DTF + 0x2290 by decide]
  simpa [Extra, AuthExtra, tupF] using
    (⟨ht', addr_keep C (regs := false) (by decide) hadd⟩ : AuthTup σ m' Xl 21 4 true ∧ AddrOk σ m')

/-- s nonempty (`DTF+0x2314`, leaf 4): `s` checked, into its byte loop (`DTF+0x235c`). -/
theorem DTF.leaf_2314_4 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[136]! (((DTF.plan img).leaves addr% DTF + 0x2314)[4]!) := by
  intro img
  refine leaf_at_x (table[136]!) (table[137]!) ((leavesAt addr% DTF + 0x2314)[4]!) (by decide)
    (DTF.cut_2314 img) (by decide) (by decide) (by decide) rfl (by decide) ?_
  intro σ m m' hA hc C
  have herr := hc _ (show SBool.eq (.init 0 768 2) (.lit 0) ∈ _ by decide)
  have hnl := hc _ (show SBool.eq (isL 0x2e0) (.lit 0) ∈ _ by decide)
  have hge := hc _ (show SBool.geu (.lit 32) (.init 0 744 8) ∈ _ by decide)
  have hne := hc _ (show SBool.ne (.init 0 744 8) (.lit 0) ∈ _ by decide)
  simp only [SBool.eval, beq_iff_eq, bne_iff_ne, ne_eq, Sym.eval_lit] at herr hnl hge hne
  have hpre := C.F.common.2.1
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  obtain ⟨L, Xo, Xl, hlive, hsh, c, hh, p, n, j, ht, pt, q, before, he, hres⟩ := end_2820 hA
  obtain ⟨he6, h', p0, hP0, hp0, -, -, hkn, hW, hd5⟩ :=
    end_s hpre h4 C.F.common.avail he hres herr hnl (geu_le hge (by decide))
  obtain ⟨hjp, hcl, -⟩ := out_n hpre h4 he.1
  have hle := he.2.2.2.2.2.2.2.2.1
  have hs5 := he.2.2.2.2.2.2.2.2.2.2.2.1
  have hp0' : p0 ≠ 0 := fun h0 => hne (by rw [hP0, h0])
  have hlen' := payload_len hpre
  have hlt : (tupPay σ c hh p j ht pt).length = pt := by
    simp only [tupPay, TX.itemPayload, List.length_take, List.length_drop]
    omega
  obtain ⟨hoff, hlenf⟩ := fld_of hs5 hd5 (by rw [hlt]; omega)
  obtain ⟨hcur, hbud, r10, r11⟩ := loop_entry (d' := table[137]!) C (by decide) (by decide)
    (lenFrom_sound C (rs' := (table[137]!).rest) (by decide)) rfl rfl (by decide) (B := 32)
    (by decide) (by decide) hP0 hp0' hp0 (hW hp0') (by omega)
  have hacc : AccAt σ m' (tupPay σ c hh p j ht pt) (c + hh + j + ht) 5 :=
    acc_init C (by decide) (by rw [hlenf]; omega) (by rw [r10, hoff, ← Nat.add_assoc])
      (by rw [r11, hoff, hlenf, ← Nat.add_assoc])
  obtain ⟨ho, l50, hb, hs, h22, l48, ha, hd, hle', h5, hq, hs5', hok, hv⟩ :=
    endAt_mono (ctx_slotsSame C (os := endSlots) (by decide)) (ctx_blk C hlive) he6
  refine ⟨⟨L, Xo, Xl, (heap_leaf C hlive).1, ?_, .inl hsh⟩, hcur, hbud⟩
  rw [show (table[137]!).pc = addr% DTF + 0x235c by decide]
  simp only [Extra, AuthExtra, Nat.reduceEqDiff, if_false, if_true]
  exact ⟨c, hh, p, n, j, ht, pt, q, ⟨ho, l50, hb, hs, h22, l48, ha, hd, hle', h5, hq, hs5', hok,
    tupV_acc hv hacc⟩, fun h => absurd h (by decide)⟩

/-! ## Out of a field's byte loop -/

/-- At a byte loop's head (`AuthTup b f true`): the tuple state, the field's consumed length `k`
(the word at `S-0x78`) within the tuple, field `f` checked. -/
theorem tup_src {d : CutData} {l : Leaf} {σ : Sig} {m m' : Machine} (C : Ctx d l σ m m')
    (h4 : σ.t = 4) (hi : (Loc.slot 0x2f8).sym d.shape.S = .init 0 0x2f8 8)
    {Xl : List (Word × Nat)} {b f : Nat} (ht : AuthTup σ m Xl b f true) :
    ∃ c h p n j ht pt q k, TupC σ m Xl c h p n j ht pt ∧ b ≤ q ∧ f ≤ q ∧
      m.reg 22 = σ.inp + w (c + h + j + ht + q) ∧ m.reg 23 = w (pt - q) ∧
      (Sym.init 0 760 8).eval (envOf d.shape σ m) = w k ∧ 1 ≤ k ∧ q + k ≤ pt ∧
      c + h + j + ht + pt ≤ σ.len ∧ skip (f + 1) (tupPay σ c h p j ht pt) = some (q + k) ∧
      TupOk (tupPay σ c h p j ht pt) (f + 1) ∧
      TupV σ m (tupPay σ c h p j ht pt) (c + h + j + ht) f true := by
  obtain ⟨c, h, p, n, j, ht, pt, q, hC, hbq, hfq, -, r22, r23, -, -, hnx, hv⟩ := of_tup ht
  obtain ⟨hok, k, lk, hk1, hqk, hsf⟩ := hnx rfl
  obtain ⟨hjp, hcl, -⟩ := out_n C.F.common.2.1 h4 hC.1
  have hle := hC.2.2.2.2.1
  exact ⟨c, h, p, n, j, ht, pt, q, k, hC, hbq, hfq, r22, r23,
    by rw [src_init C (by decide) hi, wordAt_of_load lk], hk1, hqk, by omega, hsf, hok, hv⟩

/-- chainId's loop done (`DTF+0x2068`, leaf 1): the cursor past it, `decodeItem` on the address. -/
theorem DTF.leaf_2068_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[128]! (((DTF.plan img).leaves addr% DTF + 0x2068)[1]!) := by
  intro img
  refine leaf_call_xo (table[128]!) (table[129]!) (siteAt 129) ((leavesAt addr% DTF + 0x2068)[1]!)
    F2.entry (by decide) (DTF.cut_2068 img) (by decide) (coreChkL_0 (by decide))
    (coreChkL_obl (by decide) (DTF.cut_2068 img) (by decide)) (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[128]!).pc = addr% DTF + 0x2068 by decide] at hx
  obtain ⟨c, h, p, n, j, ht, pt, q, k, hC, -, hfq, r22, r23, hkv, hk1, hqk, hcl, hsf, hok, hv⟩ :=
    tup_src C (arm4 C.F.arms (by decide)) (by decide)
      (show AuthTup σ m Xl 0 0 true by simpa [Extra, AuthExtra] using hx)
  have hv' := tupV_exit C hc (f := 0) (by decide) (by decide) (by decide) hv (x := .var 42)
    (by decide) (by decide) (by decide)
  have ht' := tup_adv C (b := 0) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (Nat.zero_le _) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[129]!).pc σ m' Xl := by
    rw [show (table[129]!).pc = addr% DTF + 0x20f4 by decide, siteX_tup0 (.inr rfl),
      show tupF addr% DTF + 0x20f4 = 0 + 1 by decide]
    exact ⟨ht', e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- nonce's loop done (`DTF+0x2184`, leaf 1): the cursor past it, `decodeItem` on yParity. -/
theorem DTF.leaf_2184_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[131]! (((DTF.plan img).leaves addr% DTF + 0x2184)[1]!) := by
  intro img
  refine leaf_call_xo (table[131]!) (table[132]!) (siteAt 132) ((leavesAt addr% DTF + 0x2184)[1]!)
    F2.entry (by decide) (DTF.cut_2184 img) (by decide) (coreChkL_0 (by decide))
    (coreChkL_obl (by decide) (DTF.cut_2184 img) (by decide)) (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[131]!).pc = addr% DTF + 0x2184 by decide] at hx
  obtain ⟨htm, hadd⟩ : AuthTup σ m Xl 21 2 true ∧ AddrOk σ m := by
    simpa [Extra, AuthExtra, tupF] using hx
  obtain ⟨c, h, p, n, j, ht, pt, q, k, hC, hbq, hfq, r22, r23, hkv, hk1, hqk, hcl, hsf, hok, hv⟩ :=
    tup_src C (arm4 C.F.arms (by decide)) (by decide) htm
  have hv' := tupV_exit C hc (f := 2) (by decide) (by decide) (by decide) hv (x := .var 42)
    (by decide) (by decide) (by decide)
  have ht' := tup_adv C (b := 21) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (by omega) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[132]!).pc σ m' Xl := by
    rw [show (table[132]!).pc = addr% DTF + 0x21c8 by decide, siteX_tup21 (.inr (.inl rfl)),
      show tupF addr% DTF + 0x21c8 = 2 + 1 by decide]
    exact ⟨ht', addr_keep C (regs := false) (by decide) hadd, e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- yParity's loop done (`DTF+0x2204`, leaf 1): the cursor past it, `decodeItem` on r. -/
theorem DTF.leaf_2204_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[133]! (((DTF.plan img).leaves addr% DTF + 0x2204)[1]!) := by
  intro img
  refine leaf_call_xo (table[133]!) (table[134]!) (siteAt 134) ((leavesAt addr% DTF + 0x2204)[1]!)
    F2.entry (by decide) (DTF.cut_2204 img) (by decide) (coreChkL_0 (by decide))
    (coreChkL_obl (by decide) (DTF.cut_2204 img) (by decide)) (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[133]!).pc = addr% DTF + 0x2204 by decide] at hx
  obtain ⟨htm, hadd⟩ : AuthTup σ m Xl 21 3 true ∧ AddrOk σ m := by
    simpa [Extra, AuthExtra, tupF] using hx
  obtain ⟨c, h, p, n, j, ht, pt, q, k, hC, hbq, hfq, r22, r23, hkv, hk1, hqk, hcl, hsf, hok, hv⟩ :=
    tup_src C (arm4 C.F.arms (by decide)) (by decide) htm
  have hv' := tupV_exit C hc (f := 3) (by decide) (by decide) (by decide) hv (x := .var 42)
    (by decide) (by decide) (by decide)
  have ht' := tup_adv C (b := 21) (by decide) (by decide) (by decide) (ctx_blk C hlive) hC r22 r23
    hkv hqk (by omega) (by omega) (by omega) hsf hok hv'
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have e11 := ctx_same C (i := 11) (i' := 22) (by decide) (by decide) (by decide)
  have e12 := ctx_same C (i := 12) (i' := 23) (by decide) (by decide) (by decide)
  have hsx : SiteX (table[134]!).pc σ m' Xl := by
    rw [show (table[134]!).pc = addr% DTF + 0x2248 by decide, siteX_tup21 (.inr (.inr rfl)),
      show tupF addr% DTF + 0x2248 = 3 + 1 by decide]
    exact ⟨ht', addr_keep C (regs := false) (by decide) hadd, e11, e12⟩
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

/-- r's loop done (`DTF+0x2290`, leaf 1): the tuple consumed (`AuthEnd`), `decodeItem` on s at
the cursor past r. -/
theorem DTF.leaf_2290_1 : ∀ img : Image,
    LeafGoal (DTF.plan img) (DTF.plan img).cuts[135]! (((DTF.plan img).leaves addr% DTF + 0x2290)[1]!) := by
  intro img
  refine leaf_call_xo (table[135]!) (table[136]!) (siteAt 136) ((leavesAt addr% DTF + 0x2290)[1]!)
    F2.entry (by decide) (DTF.cut_2290 img) (by decide) (coreChkL_0 (by decide))
    (coreChkL_obl (by decide) (DTF.cut_2290 img) (by decide)) (by decide) rfl rfl (by decide) ?_
  intro σ m m' hA hc C CF
  have hlen64 : σ.len < 2 ^ 64 := (σ.m.reg 14).isLt
  have h4 : σ.t = 4 := arm4 C.F.arms (by decide)
  obtain ⟨L, Xo, Xl, hlive, hx, hsh⟩ := extra_heap C (by decide) (by decide) hA
  rw [show (table[135]!).pc = addr% DTF + 0x2290 by decide] at hx
  obtain ⟨htm, hadd⟩ : AuthTup σ m Xl 21 4 true ∧ AddrOk σ m := by
    simpa [Extra, AuthExtra, tupF] using hx
  obtain ⟨c, h, p, n, j, ht, pt, q, k, hC, hbq, hfq, r22, r23, hkv, hk1, hqk, hcl, hsf, hok, hv⟩ :=
    tup_src C h4 (by decide) htm
  have hv' := tupV_exit C hc (f := 4) (by decide) (by decide) (by decide) hv (x := .var 42)
    (by decide) (by decide) (by decide)
  have a11 := adv_reg C (r := 11) (by decide) (by decide) r22 hkv
  have a12 := len_reg C (r := 12) (by decide) (by decide) r23 hkv (by omega) (by omega)
  have he : AuthEnd σ m' Xl 5 true false := end_of C.F.common.2.1 h4
    (tupC_keep C (by decide) (ctx_blk C hlive) hC)
    (by omega) (addr_keep C (regs := false) (by decide) hadd) (by omega) hqk hsf hok hv'
    (by rw [show (11 : Fin 32) = Fin.ofNat 32 11 from rfl, a11, Nat.add_assoc])
    (by rw [show (12 : Fin 32) = Fin.ofNat 32 12 from rfl, a12, Nat.sub_sub])
  have hsx : SiteX (table[136]!).pc σ m' Xl := by
    rw [show (table[136]!).pc = addr% DTF + 0x2314 by decide, siteX_end]
    exact he
  exact field_call C CF (ko := 0x2e0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a11 a12 (by omega) (heap_leaf C hlive).1 hsh hsx (by decide)
    (by decide)
    (by decide) rfl rfl (by decide)

end ZesuExec.Fn.DTF
