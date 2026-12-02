import ZesuExec.Fn.Memmove.Final

/-!
# `memmove`'s end theorem for importers not yet converted

`Fn/SortBlock/C10553/Plan.lean` imports this module for `memmove_spec`; an edit to it rebuilds
174 modules (`build.py --cone`), over S38.8's 100, so its import line stays until SortBlock is
converted. The proofs are in `Run.lean` (over `image`) and `Final.lean` (at `zesuImage`).
-/
