import ZesuExec.Fn.Entry.Spec
import ZesuExec.Sym.SmartLemmas

/-!
# Memory facts of the entry chain, and the allocator's bytes (plan S19)

`elfM`: a machine whose memory is the loaded writable sections (`rwByte`) everywhere; it is in
the allocator's start-up state (`init_elfM`), and a machine that agrees with a loaded start state
outside `Written` has its allocator bytes (`arena_elf`), so it is in that state too
(`init_of_arena`).
-/

namespace ZesuExec.Fn.Entry
open ZesuExec ZesuExec.Machine ZesuExec.Sym ZesuExec.Fn.Alloc

theorem readBytes_congr {mem mem' : Word → Option Byte} : ∀ {a k : Nat},
    (∀ t < k, mem' (BitVec.ofNat 64 (a + t)) = mem (BitVec.ofNat 64 (a + t))) →
    readBytes mem' a k = readBytes mem a k
  | _, 0, _ => rfl
  | a, k + 1, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have hr := readBytes_congr (mem := mem) (mem' := mem') (a := a + 1) (k := k) fun t ht => by
      have := h (t + 1) (by omega)
      rwa [show a + (t + 1) = a + 1 + t by omega] at this
    simp only [readBytes, h0, hr]

theorem readBytes_write_miss {mem : Word → Option Byte} {a b k n : Nat} {w : Word}
    (hb : b + n ≤ 2 ^ 64) (ha : a + k ≤ 2 ^ 64) (h : a + k ≤ b ∨ b + n ≤ a) :
    readBytes (writeBytes mem b w n) a k = readBytes mem a k :=
  readBytes_congr fun t ht => by
    rw [writeBytes_apply hb, if_neg]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem readBytes_write_hit {mem : Word → Option Byte} {a n : Nat} {v : Word}
    (ha : a + n ≤ 2 ^ 64) : readBytes (writeBytes mem a v n) a n = some (byteList (byteOf v) 0 n) :=
  readBytes_of fun t ht => by rw [writeBytes_hit ht ha, Nat.zero_add]

theorem writeBytes_out {mem : Word → Option Byte} {b n : Nat} {v x : Word} (hb : b + n ≤ 2 ^ 64)
    (h : ¬ (b ≤ x.toNat ∧ x.toNat < b + n)) : writeBytes mem b v n x = mem x := by
  rw [writeBytes_apply hb, if_neg h]

theorem rd_eq {m : Machine} {a : Nat} (h : readable a 8 = true) (ha : a < 2 ^ 64) :
    rd m a = (readBytes m.mem a 8).map ofBytesLE := by
  unfold rd Machine.load; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, if_pos h]

/-- `rd` reads only the 8 bytes at `a`. -/
theorem rd_congr {m m' : Machine} {a : Nat} (ha : a + 8 < 2 ^ 64)
    (h : ∀ t < 8, m.mem (BitVec.ofNat 64 (a + t)) = m'.mem (BitVec.ofNat 64 (a + t))) :
    rd m a = rd m' a := by
  unfold rd Machine.load
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), readBytes_congr h]

/-! ## The allocator's bytes -/

theorem arena_not_written {a : Word} (h : Arena a) : ¬ Written a := by
  unfold Arena flBase posAddr heapTop at h; unfold Written callSp stackTop bumpAddr; omega

theorem arena_loaded {a : Word} (h : Arena a) : bssLo ≤ a.toNat ∧ a.toNat < heapTop := by
  unfold Arena flBase posAddr heapTop at h; unfold bssLo heapTop; omega

theorem heapVars_all : (List.range 16).all (fun d => heapVars.getD d 0 ==
    if d < 8 then BitVec.ofNat 8 (heapLo >>> (8 * d))
    else BitVec.ofNat 8 (heapTop >>> (8 * (d - 8)))) = true := by decide +kernel

theorem heapVars_eq (d : Nat) (hd : d < 16) : heapVars.getD d 0 =
    if d < 8 then BitVec.ofNat 8 (heapLo >>> (8 * d))
    else BitVec.ofNat 8 (heapTop >>> (8 * (d - 8))) := by
  have := List.all_eq_true.mp heapVars_all d (List.mem_range.mpr hd)
  simpa using this

/-- The loaded writable sections everywhere. -/
def elfM : Machine := ⟨fun _ => 0, 0, fun a => some (rwByte a.toNat)⟩

/-- The loaded sections are the allocator's start-up state. -/
theorem init_elfM : Init elfM where
  present _ _ := rfl
  heads := by decide
  pos := by decide
  top := by decide

/-- `Init` depends only on the allocator's bytes. -/
theorem init_of_arena {m m' : Machine} (h : ∀ a, Arena a → m.mem a = m'.mem a) (hi : Init m') :
    Init m := by
  have hA : ∀ b, (∀ t < 8, Arena (BitVec.ofNat 64 (b + t))) → b + 8 < 2 ^ 64 → rd m b = rd m' b :=
    fun b hb hl => rd_congr hl fun t ht => h _ (hb t ht)
  refine ⟨fun a ha => by rw [h a ha]; exact hi.present a ha, fun k hk => ?_, ?_, ?_⟩
  · rw [← hi.heads k hk]
    refine hA _ (fun t ht => ?_) (by unfold flBase; omega)
    unfold Arena; left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold flBase; omega)]; omega
  · rw [← hi.pos]
    refine hA _ (fun t ht => ?_) (by unfold posAddr; omega)
    unfold Arena; right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold posAddr; omega)]
    unfold posAddr heapTop; omega
  · rw [← hi.top]
    refine hA _ (fun t ht => ?_) (by unfold topAddr; omega)
    unfold Arena; right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold topAddr; omega)]
    unfold topAddr posAddr heapTop; omega

/-- The allocator's bytes of a machine that agrees with a loaded `m0` outside `Written`. -/
theorem arena_elf {m0 m : Machine} (hl : ElfLoaded m0) (hs : SameOutside Written m0 m) :
    ∀ a, Arena a → m.mem a = elfM.mem a := by
  intro a ha
  rw [hs a (arena_not_written ha), hl a (arena_loaded ha).1 (arena_loaded ha).2]
  rfl

end ZesuExec.Fn.Entry
