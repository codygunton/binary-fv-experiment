import ZesuExec.Fn.BaDetect.HashMap

/-!
# `detectAndRecord`: register overrides and frame words

`ovL` (register overrides of a cut state from a list) and `FrameU64` (8 frame bytes holding a
word), copied from `Fn/MergeInPlace` (`Cuts.lean`, `Spill.lean`) so that this function imports no
other function's proof modules (programme plan S38.5).
-/

namespace ZesuExec.Fn.BaDetect
open ZesuExec ZesuExec.Sym ZesuExec.Fn.HashMap

/-- Register overrides from a list. -/
def ovL (l : List (Nat × Sym)) (i : Nat) : Option Sym := (l.find? (·.1 == i)).map (·.2)

/-- The 8 bytes at `f + off` are those of `v`. -/
def FrameU64 (mh : Machine) (f : Word) (off : Nat) (v : Word) : Prop :=
  ∀ t < 8, mh.mem (f + w (off + t)) = some (byteOf v t)

theorem FrameU64.keep {mh m' : Machine} {f : Word} {off : Nat} {v : Word} (h : FrameU64 mh f off v)
    (hk : ∀ t < 8, m'.mem (f + w (off + t)) = mh.mem (f + w (off + t))) : FrameU64 m' f off v :=
  fun t ht => by rw [hk t ht]; exact h t ht

end ZesuExec.Fn.BaDetect
