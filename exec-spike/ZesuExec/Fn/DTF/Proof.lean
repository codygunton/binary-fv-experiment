import ZesuExec.Fn.DTF.Reach
import ZesuExec.Fn.DTF.Snaps

/-!
# DTF over any image that contains its own: `dtf_contract_of`

`DTF.reach` (`Reach.lean`, `zesu_assemble DTF` with no open item; `DTF.plan img` over any image
`img` with `image.Sub img`, its runs over `image`) at the entry cut: the assertion is `PreAt` of
the entry machine (`AEntry`), the budget `K + 256 · len` (`budgetOf`, the entry's `rest` length
in `a4`), at most `bound` since the payload lies in the input buffer or RAM: DTF's
`Contract img`, given the contracts of F0, F1, F2, F4 and TX over `img` and
`Image.RoRange img`. `Final.lean` takes it to `zesuImage`. Registered beside it (contract rule):
`pre_nonvacuous` (`Final.lean`) and `post_snapshot`.
-/

namespace ZesuExec.Fn.DTF
open ZesuExec ZesuExec.Sym ZesuExec.Machine ZesuExec.Vc

/-- The payload of a `PreAt` machine has at most `2^30` bytes. -/
theorem len_le {img : Image} {A : AllocContract img} {g : Params} {m : Machine}
    (hpre : PreAt img A g m) : (m.reg 14).toNat ≤ 2 ^ 30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, harea, -⟩ := hpre
  unfold TX.InputArea at harea
  rcases harea with ⟨h1, h2⟩ | h
  · simp only [Layout.inputLo, Layout.inputHi] at h1 h2; omega
  · simp only [RamRange, Layout.ramLo, Layout.ramHi] at h; omega

/-- DTF meets its contract over any image `img` containing `image` whose read-only bytes lie in
`.rodata`, for every allocator meeting `AllocContract img`, given its callees' contracts over
`img`. -/
theorem dtf_contract_of (img : Image) [Image.RoRange img] (h : image.Sub img)
    (hF0 : F0.Contract img) (hF1 : F1.Contract img) (hF2 : F2.Contract img)
    (hF4 : F4.Contract img) (hTX : TX.Contract img) : Contract img :=
  fun A g m hpc hpre =>
    let σ : Sig := ⟨A, g, m, hF0, hF1, hF2, hF4, hTX, inferInstance, h⟩
    (DTF.reach img h (mkCut (table[0]!)) (List.mem_map_of_mem
      (targetOf_spec (pc := entry) (d' := table[0]!) rfl).1) σ m (by
      show (if (table[0]!).pc = entry then AEntry else ACut (table[0]!)) σ m
      rw [if_pos (by decide)]
      exact ⟨rfl, hpc, hpre⟩)).mono (by
      show (budgetAt (table[0]!).pc).1 + 256 * restLen (table[0]!) σ m +
        innerOf σ m (budgetAt (table[0]!).pc).2 ≤ bound
      rw [show budgetAt (table[0]!).pc = (34359750741, .none) from rfl]
      unfold restLen
      rw [show (table[0]!).rest.find? (·.len) = some ⟨.reg 14, true, 0⟩ by decide]
      simp only [innerOf, Loc.word]
      have := len_le hpre
      unfold bound
      rw [show (Fin.ofNat 32 14 : Fin 32) = 14 from rfl]
      omega) fun _ h => h

/-- Contract rule (b): DTF's `Pre` and `Post` hold on the Unicorn snapshots `test/snapshots/DTF`
(`tools/snap_post.py --kind dtf`), evaluated by `decide`. -/
theorem post_snapshot : snaps.all dtfOk = true := by decide +kernel

end ZesuExec.Fn.DTF
