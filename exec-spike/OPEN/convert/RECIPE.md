# Converting a function to its own image (programme plan S38.5)

Worked examples (S38.4): `Fn/F0` (`alt_fl_alloc.remap`, no plan, no callee), the `Fn/Rotate`
family (`mem.rotate__anon_8330`, `_10572`, `_12629`; plans without callees) and `Fn/F1`
(`ensureTotalCapacity`, a `PlanW` whose callees are reached through a table and a summary): see
"Functions with callees" at the end.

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
`C8330/Spec.lean` 15; F1 `Spec.lean` 79 → 80, F1 `Proof.lean` 71 → 72 (both + the new
`Final.lean`). No cone shrinks yet: the callers (unconverted) import the callee's `Final.lean`,
which imports its proofs (TX and DTF also import F1's `Lemmas.lean` / `Vc.lean`). The cones
shrink when the callers are converted and import only the callee's `Spec.lean` (S38.5).

## Functions with callees (F1, S38.4)

A plan whose callees' contracts are hypotheses over an arbitrary image is a plan over that
image, `F.plan (img : Image)`, with its runs over `F.image` (`Vc.vc_sound_of`, `vc_soundW_of`,
`Sym.run_sound_of_sub`, `runWith_sound_of_sub`). On top of the steps above:

1. **Callees' interfaces from their `Spec.lean` only.** Everything a caller's statement or
   snapshot check needs from a callee lives in the callee's `Spec.lean` (F1: `AllocContract` and
   `Alloc.arenaB` moved into `Fn/Alloc/Spec.lean`, same names). Lemmas only the caller uses move
   into the caller (F0's `runWith` summary is `Fn/F1/Remap.lean`: `remapSummary`, `remapPost`).
2. **Spec.lean**: the contract over `img` and the callee interfaces over `img`: `PreAt img A L
   items` (`A : AllocContract img`), `PostAt`, the stronger `PostKeepAt`, and `def Contract img :=
   ∀ A L items, Spec img entry bound (PreAt img A L items) (PostKeepAt img A L items)`.
3. **Lemmas**: generic in the image (`{img : Image} (A : AllocContract img)`); a fact that read-only
   bytes are not RAM takes `[Image.RoRange img]` (`rodata_low`, `Inv.ro`).
4. **The plan**: `σ = Sig img` carries the callees' contracts over `img` (`c0 : F0.Contract img`;
   `A : AllocContract img`), `ro : img.RoRange`, and the old ghost state; cuts and callees are
   `{img}`-generic (`cE : Cut (Sig img)`, `allocC : Callee (Sig img) img`, `Callee.memcpy (Sig img)
   img`); `def vcPlan (img : Image) : PlanW (Sig img) img`; runs over `image` (`sym_runw … :=
   runWith image …`); `zesu_planw F1 (img) over image := vcPlan img` (`zesu_plan F (img) over E`
   for a `Plan`).
5. **Items** are `∀ img : Image, LeafGoal (F1.plan img).toPlan (F1.plan img).cuts[i]! …` (the
   statement over `F.plan img`); a hand proof starts `intro img`, a generated one is `by intro img;
   leaf_diag` (`zmap autoleaves` renders the query's statement and tactic as they are). A callee's
   `CallGoal` uses the contract in `g` (`c0 mc hpc (hpre : F0.PreAt img mc)`); destructure
   `g` as `⟨A, L, items, m, c0, ro⟩`.
6. **Proof.lean**: `zesu_assemblew F1` gives `F1.reach : ∀ img, image.Sub img → ∀ c ∈ (F1.plan
   img).cuts, …` (the run equations as closed theorems `F1.run_<off>` at `image`); then
   `theorem f1_spec_of (img) [Image.RoRange img] (h : image.Sub img) (hF0 : F0.Contract img) :
   Contract img`.
7. **Final.lean**: `Pre`, `Post`, `PostKeep` with their old text at `zesuImage`; `f1_spec_keep :=
   f1_spec_of zesuImage image_sub (F0.f0_spec_of zesuImage F0.image_sub)` (the instance
   `RoRange zesuImage` from `Fn/Common`), `f1_spec`, `pre_nonvacuous`; lemmas about `zesuImage`
   callers use (`zesu_rodata_low`). Callers import `F1.Final` in place of `F1.Proof`.

| File | Before | After |
|---|---|---|
| `Spec.lean` | `Pre (A : AllocContract zesuImage) L items`, `Post`, witness | `PreAt img A L items`, `PostAt`, `PostKeepAt`, `Contract img`; imports `Addr`, `Fn/Base`, `Alloc/Spec` |
| `Lemmas.lean` | `Entry (A : AllocContract zesuImage)`; imports `F0/Final`, `Image/Names` | `Entry {img} (A : AllocContract img)`; `Inv.ro [RoRange img]`; imports `F0/Spec` |
| `Vc.lean` | `Sig`; `PlanW Sig zesuImage`; `runWith zesuImage`; `F0.f0_spec` | `Sig img` (`c0`, `ro`); `vcPlan img : PlanW (Sig img) img`; `runWith image`; `g.c0`; `zesu_planw F1 (img) over image` |
| `Auto1.lean` | `… : LeafGoal F1.plan … := by leaf_diag` | `… : ∀ (img : ZesuExec.Image), LeafGoal (F1.plan img) … := by intro img; leaf_diag` |
| `Proof.lean` | `f1_spec_keep`, `f1_spec` at `zesuImage` | `f1_spec_of (img) [RoRange img] (h) (hF0) : Contract img` |
| `Final.lean` | (none) | `Pre`, `Post`, `PostKeep` (old text), `f1_spec_keep`, `f1_spec`, `pre_nonvacuous`, `zesu_rodata_low` |
