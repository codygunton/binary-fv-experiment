import ZesuExec.Fn.SszRoot.Model
import ZesuExec.Fn.SszRoot.Addr
import ZesuExec.Fn.SszRoot.Image

/-!
# The rodata `sparseRoot` reads: `ZERO_HASHES` and the zero chunk

`tableEntry i`: entry `i` of `ZERO_HASHES` (`__anon_6497+0x0 + 32 i`) in `sparseRoot`'s own image
`Sparse.image`; `zeroHash_eq_table`: it is `zeroHash i` for `i < 26`. `zeroChunk_ro`: the zero
chunk `__anon_1319+0x0` in any image that contains `Sparse.image`.
-/

namespace ZesuExec.Fn.SszRoot
open ZesuExec

/-- Byte `j` of entry `i` of `ZERO_HASHES` in the image (`__anon_6497+0x0 + 32 i + j`). -/
def tableEntry (i : Nat) : List Byte :=
  (List.range 32).map fun j =>
    BitVec.ofNat 8 ((Sparse.image.rodataByte? (sym% __anon_6497 + 0x0 + 32 * i + j)).getD 0)

theorem tableEntry_zero : tableEntry 0 = zeroChunk := by decide +kernel

theorem tableEntry_succ : ∀ i < 25, tableEntry (i + 1) = sha2 (tableEntry i) (tableEntry i) := by
  decide +kernel

theorem zeroHash_eq_table : ∀ i, i < 26 → zeroHash i = tableEntry i
  | 0, _ => tableEntry_zero.symm
  | i + 1, h => by
    rw [tableEntry_succ i (by omega), ← zeroHash_eq_table i (by omega)]; rfl

theorem zeroChunk_image : ∀ j < 32, Sparse.image.rodataByte? (sym% __anon_1319 + 0x0 + j) = some 0 := by
  decide +kernel

/-- The zero chunk in any image that contains `Sparse.image`. -/
theorem zeroChunk_ro {img : Image} (hsub : Sparse.image.Sub img) :
    ∀ j < 32, img.rodataByte? (sym% __anon_1319 + 0x0 + j) = some 0 :=
  fun j hj => hsub.rodata _ _ (zeroChunk_image j hj)

end ZesuExec.Fn.SszRoot
