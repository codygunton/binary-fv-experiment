# Converting a function to its own image (programme plan S38.5)

Worked examples (S38.4): `Fn/F0` (`alt_fl_alloc.remap`, no plan, no callee) and the `Fn/Rotate`
family (`mem.rotate__anon_8330`, `_10572`, `_12629`; plans without callees). F1 (callees through
a table) is not converted: see "Functions with callees" at the end.

## Steps, in order

1. **Register the item** in `map/convert.json`: `item`, `dir`, `converted: false`, and per
   function `ns` (its `addr%` namespace), `lean_ns`, `dir`, `symbols` (ELF symbols of its code),
   `rodata` (`["0x<addr>", len]` of every read-only segment of `Image/Gen.lean` it reads; a
   function that loads a constant table or a vtable, e.g. F1's `alt_fl_alloc.vtable`, needs it).
2. **Generate** `python3 -m zmap gen`: writes `<dir>/Addr.lean` (`zesu_fn NS := (entry, size)
   [data names its files use]`) and `<dir>/Image.lean` (`image`, its segments copied from
   `Image/Gen.lean`, and `instance : Image.RoRange image`). Never edit them.
3. **Spec.lean**: import `<dir>/Addr.lean`, `Fn/Base.lean` (not `Fn/Common`, `Image/Names`,
   `Image/Gen`). Keep `entry`, `bound`, `Post` unchanged; turn `Pre` into `PreAt (img : Image)`
   (the same body with `zesuImage` replaced by `img`); add
   `def Contract (img : Image) : Prop := Spec img entry bound (PreAt img) Post`.
   Definitions that mention `zesuImage` (the non-vacuity witness) move to `Final.lean`.
   A family keeps its family `Spec.lean` generic (`PreAt c img`, helpers such as `Common` take
   `img`), and each copy gets a `Spec.lean` with `cfg`, `entry`, `bound` and `Contract`.
4. **Runs and plans** over `image`: `sym_run … := run image …`, `Plan σ image`, every
   assertion over `image` (`PreAt cfg image`, `OuterA cfg image …`). Shared lemmas take
   `{img : Image}` (and `[Image.RoRange img]` when they tell read-only bytes from RAM; `leaf_check`
   synthesizes that instance).
5. **Proof.lean**: the end theorem over `image` (`F.reach` / `run_sound` as before), then
   `theorem f_spec_of (img : Image) (h : image.Sub img) : Contract img` by `Spec.of_sub h …
   fun _ hp => ⟨hp.1.of_sub h, hp.2⟩` (for a run without plan: `run_sound_of_sub h run0 …`).
6. **Final.lean** (imports `Proof.lean`, `Image/All.lean`, callees' `Final.lean`; may import
   `Fn/Common`): `def Pre … := <the old body with zesuImage>` (same text, so the statement hash
   is unchanged), the end theorem `f_spec : Spec zesuImage entry bound Pre Post :=
   f_spec_of zesuImage image_sub`, the Sail theorem, `pre_nonvacuous` and its witness.
7. **Imports elsewhere**: `Axioms.lean`, `Sail.lean`, `ZesuExec.lean` and every caller that
   used the end theorem import `Final.lean` instead of `Proof.lean`; snapshot checks import
   `Spec.lean`. Add the guard `#print axioms f_spec_of` to the function's `Axioms.lean`.
8. **Mark converted** (`"converted": true`), `python3 -m zmap gen` again (adds
   `F.image_sub` to `Image/All.lean`), then `tools/build.py` on the directory, `zmap check`
   (import rules), `lake exe zesu-status` (spec/pre/post hashes unchanged).

## Before and after, by kind of file

| File | Before | After |
|---|---|---|
| `Addr.lean` | (none; `Image/Names.lean`) | generated: `zesu_fn F0 := (0x8004218c, 0x24)` |
| `Image.lean` | (none; `zesuImage` in `Image/Gen.lean`) | generated: `def image : Image`, `instance : Image.RoRange image` |
| `Spec.lean` | imports `Fn/Common`, `Image/Names`; `def Pre m := RodataLoaded zesuImage m ∧ …`; witness | imports `Addr`, `Fn/Base`; `def PreAt img m := RodataLoaded img m ∧ …`; `def Contract img := Spec img entry bound (PreAt img) Post` |
| `Runs.lean` | `sym_run runE := run zesuImage cutPcs …`; `cfg`, `entry` here | `sym_run runE := run image cutPcs …`; `cfg`, `entry` in `Spec.lean` |
| `Vc.lean` / `Forms.lean` | `Plan Machine zesuImage`; `Pre cfg m`; `OuterA cfg …` | `Plan Machine image`; `PreAt cfg image m`; `OuterA cfg image …` |
| `Leaves.lean` | imports `Image/Names` | no `Image/Names` (addresses from `Addr.lean`) |
| `Proof.lean` | `theorem f_spec : Spec zesuImage …` | `theorem f_spec_image : Spec image …`, `theorem f_spec_of (img) (h : image.Sub img) : Contract img` |
| `Final.lean` | (none) | `def Pre` (old text), `f_spec := f_spec_of zesuImage image_sub`, `f_sail`, `pre_nonvacuous` |
| `Axioms.lean` | imports `Proof` | imports `Final`; also guards `f_spec_of` |

## Measured (S38.4, `build.py --cone`)

Before → after (modules rebuilt): F0 `Spec.lean` 91 → 92, F0 `Proof.lean` 88 → 88; Rotate
family `Spec.lean` 413 → 420, `C8330/Runs.lean` 13 → 13, `C8330/Proof.lean` 6 → 7, the new
`C8330/Spec.lean` 15; F1 unchanged (not converted). No cone shrinks yet: the callers
(unconverted) import the callee's `Final.lean`, which imports its proofs. The cones shrink when
the callers are converted and import only the callee's `Spec.lean` (S38.5).

## Functions with callees (not done in S38.4)

A plan whose callees' contracts are hypotheses at an arbitrary image needs the plan over that
image while its runs are over `F.image`. The engine has it: `Vc.vc_sound_of ev hev P` and
`Vc.vc_soundW_of` (runs over `ev`, `ev.Sub img`), `Sym.run_sound_of_sub`,
`Sym.runWith_sound_of_sub` (a summarised call's `CallHyp` at `img`). Missing: `zesu_plan` /
`zesu_assemble` / `zesu_planw` / `zesu_assemblew` accept only a closed `F.plan`; a plan
`F.plan (img : Image)` needs item statements `∀ img, …`, `reach (img) (h : F.image.Sub img)`
from `vc_sound_of`, `zmap autoleaves` texts with the binder, and `zesu-status` reading a plan
under a binder. Then F1: `Sig img` with `A : AllocContract img` and `F0.Contract img`,
`PlanW (Sig img) img`, runs over `F1.image`.
