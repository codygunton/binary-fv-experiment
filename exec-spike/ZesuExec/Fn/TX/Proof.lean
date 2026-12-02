import ZesuExec.Fn.TX.Calls
import ZesuExec.Fn.TX.Done
import ZesuExec.Fn.TX.Auto

/-!
# TX over any image that contains its own: `tx_contract_of`

`zesu_assemble TX` collects the leaf theorems `zesu_auto TX` closes (a query on `Facts.lean`,
after the `@[zesu_fact]` lemmas; the generated `Auto<k>.lean`), the cut lemmas and leaf
theorems of `Vc.lean`, `Ret.lean`, `Store.lean` and the leaf modules into `TX.reach` (`TX.plan img`
over any image `img` with `image.Sub img`, its runs over `image`). At the entry cut the
assertion is `PreAt` of the entry machine and the budget `32 · len + 424`, at most `bound` since
the input lies in the input buffer or RAM: TX's `Contract img`, given the contracts of F0, F1,
F2, F4 and F5 over `img` and `Image.RoRange img`. `Final.lean` takes it to `zesuImage`.
-/

namespace ZesuExec.Fn.TX
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

zesu_assemble TX

/-- The input of a `PreAt` machine has at most `2^30` bytes. -/
theorem len_le {img : Image} {A : AllocContract img} {g : Params} {m : Machine}
    (hpre : PreAt img A g m) : (wordAt m (m.reg 12 + 8)).toNat ≤ 2 ^ 30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, harea, -⟩ := hpre
  unfold InputArea at harea
  rcases harea with ⟨h1, h2⟩ | h
  · simp only [Layout.inputLo, Layout.inputHi] at h1 h2; omega
  · simp only [RamRange, Layout.ramLo, Layout.ramHi] at h; omega

/-- TX meets its contract over any image `img` containing `image` whose read-only bytes lie in
`.rodata`, for every allocator meeting `AllocContract img`, given its callees' contracts over
`img`. -/
theorem tx_contract_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hF0 : F0.Contract img) (hF1 : F1.Contract img) (hF2 : F2.Contract img)
    (hF4 : F4.Contract img) (hF5 : F5.Contract img) : Contract img :=
  fun A g m hpc hpre => (TX.reach img h cutEntry (by simp [TX.plan, vcPlan])
    ⟨A, g, m, hF0, hF1, hF2, hF4, hF5, inferInstance⟩ m ⟨rfl, hpc, hpre⟩).mono (by
      show 32 * (wordAt m (m.reg 12 + 8)).toNat + 424 ≤ bound
      have := len_le hpre; unfold bound; omega) fun _ h => h

end ZesuExec.Fn.TX
