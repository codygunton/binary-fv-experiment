import ZesuExec.Fn.SszRoot.ProgRec

/-!
# `progressiveRootAt` (`progressiveRootAt+0x0`): the contract over any image that contains its own

`prog_spec_at`: `prog_reaches` per depth and length, given `zkvm_sha256`'s contract on 64 bytes
(`ShaAt img`) and `sparseRoot`'s (`Sparse.Contract img`) over `img`; `prog_spec_of`: the same from
`Sha256.Contract img` (programme plan S38.5). `Final.lean` discharges both at `zesuImage`.
-/

namespace ZesuExec.Fn.SszRoot.Prog
open ZesuExec ZesuExec.Machine ZesuExec.Fn

theorem prog_spec_at (img : Image) [Image.RoRange img] (h : image.Sub img) (hsha : ShaAt img)
    (hsp : Sparse.Contract img) : Contract img := by
  rintro d n m hpc ⟨hpre, rfl, rfl⟩
  exact prog_reaches hsha hsp h m hpc hpre

/-- `progressiveRootAt`'s contract for any image `img` that contains its own image, given the
contracts of `zkvm_sha256` and `sparseRoot` over `img`. -/
theorem prog_spec_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hsha : Sha256.Contract img) (hsp : Sparse.Contract img) : Contract img :=
  prog_spec_at img h (hsha 64) hsp

end ZesuExec.Fn.SszRoot.Prog
