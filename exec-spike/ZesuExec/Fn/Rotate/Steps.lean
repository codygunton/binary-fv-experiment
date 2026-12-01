import ZesuExec.Fn.Rotate.Cuts

/-!
# `std.mem.rotate`: the reversal lemmas as `leaf_check` step lemmas (programme plan S33 step 2)

`revAt_zero` and `rev_short` are equations between byte functions, and `slice_next`/`slice_end`
name the finished swap's byte count as the element size. A step lemma closes a fact by its head
(`SliceIs` here), so each of the four is restated with the slice as its conclusion and its
equations as premises: the byte count of the finished swap is a variable `k` with the premise
`k = E`, which `leaf_check` defers to its arithmetic stage (the leaf's loop exit), as `L / 2 = 0`
and `i + 1 = L / 2`. The statements in `Model.lean` and `Cuts.lean` are unchanged.
-/

namespace ZesuExec.Fn.Rotate
open ZesuExec ZesuExec.Vc

variable {E n lo L i k : Nat} {p : Word} {mh : Machine} {F G : Nat → Nat → Byte}

/-- `revAt_zero`: a reversal not begun is the slice it starts from. -/
@[zesu_step] theorem slice_revAt_zero (hs : SliceIs E n p mh F) :
    SliceIs E n p mh (revAt lo L 0 0 F) := by
  rw [revAt_zero]; exact hs

/-- `rev_short`: a reversal of fewer than two elements changes nothing. -/
@[zesu_step] theorem slice_rev_short (hs : SliceIs E n p mh F) (h : L / 2 = 0) :
    SliceIs E n p mh (rev lo L F) := by
  rw [rev_short F h]; exact hs

/-- `slice_next`: all `E` bytes of swap `i` done is swap `i + 1` not begun. -/
@[zesu_step] theorem slice_next_k (hs : SliceIs E n p mh (revAt lo L i k G)) (hk : k = E)
    (hi : 2 * i + 2 ≤ L) : SliceIs E n p mh (revAt lo L (i + 1) 0 G) := by
  subst hk; exact slice_next hs hi

/-- `slice_end`: the last swap done is the reversal. -/
@[zesu_step] theorem slice_end_k (hs : SliceIs E n p mh (revAt lo L i k G)) (hk : k = E)
    (hi : 2 * i + 2 ≤ L) (he : i + 1 = L / 2) : SliceIs E n p mh (rev lo L G) := by
  subst hk; exact slice_end hs hi he

end ZesuExec.Fn.Rotate
