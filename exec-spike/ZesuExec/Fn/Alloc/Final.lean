import ZesuExec.Fn.Alloc.NonVacuous
import ZesuExec.Image.All
import ZesuExec.Fn.Common
import ZesuExec.Sail.Run

/-!
# `alt_fl_alloc` at the global image: `AllocF.allocf_spec`, `AllocF.allocf_sail`, `Alloc.contract`

The end theorems of `alloc` under their names and statements since S13: `AllocF.allocf_spec_of`
at `zesuImage` (`AllocF.image_sub`, `Image/All.lean`); `sail_reaches` lifts it to the Sail model.

`AllocContract` (in `Fn/Alloc/Spec.lean` since programme plan S38.4, so that a converted caller
imports only that `Spec.lean`) is the interface callers of `alt_fl_alloc.alloc` and
`alt_fl_alloc.free` work against, transcribed without separation logic from
`altFlAllocCallSpec` and `altFlFreeCallSpec`
of zesislar's `ZesuSsz/Contracts/AltFlAllocPremises.v`: an allocator state `Heap L m` (`L` the
live blocks `(pointer, bytes)`), the memory `Priv L` the allocator owns between calls (it never
meets a live block, and `Heap L` depends only on it, `heap_frame`), the contracts of `alloc` and
`free`, and the fixed arena that is exactly `Priv L` and the live blocks (`arena_split`). A caller
owns memory outside `Priv L`; it states that its regions avoid `Priv L`. Callers' proofs are
generic in an `AllocContract`; their end theorems use `Alloc.contract`, so they carry no
allocator hypothesis.

`alloc(ctx = a0, bytes = a1, log2 alignment = a2, ret_addr = a3)` returns in `a0` either null
(the heap is unchanged) or a new block carved from `Priv L`; `free(ctx, ptr = a1, bytes = a2,
log2 alignment = a3, ret_addr)` takes a live block back. Both use 16 bytes of stack below `sp`
and return like any function (`Returns`). `remap` is F0 (`f0_spec`).

Requests carry log2 alignment at most 4 (S7 trust-base change approved by the user: DTF's
authorization list allocates 16-byte aligned tuples; zesislar's `altFlMaxLog2Alignment` is 3,
STATEMENTS.md). `free`'s precondition is `Alloc.FreePre`: besides the former assumed one, a block
of at most 8 bytes is not freed at alignment 16 (`log2_align ≤ 3 ∨ 8 < bytes`), and the callee's
16-byte frame avoids the freed block (both in STATEMENTS.md, S13).

`Alloc.contract` is the instance over the free-list invariant of `Fn/Alloc/Inv.lean`: `Heap`,
`Priv` and `Arena` are `Alloc.Heap`, `Alloc.Priv` and `Alloc.Arena`, `alloc_spec` and
`free_spec` are `Alloc.AllocF.allocf_spec` and `Alloc.FreeF.freef_spec`.

`allocImage` (`zesuImage` without its rodata), `runsIn_text` and `rodata_allocImage` stay here for
the plans of `Fn/Scratch` that still run over `allocImage` (until those are converted).
-/

namespace ZesuExec.Fn.Alloc
open ZesuExec ZesuExec.SailLink

theorem AllocF.allocf_spec (L : List (Word × Nat)) :
    Spec zesuImage allocEntry 53 (AllocPre L) (AllocPost L) :=
  AllocF.allocf_spec_of zesuImage AllocF.image_sub L

theorem AllocF.allocf_sail (L : List (Word × Nat)) {m : Machine} {s : BinaryFv.RiscV.State}
    (h : Rel zesuImage m s) (hpc : m.pc.toNat = allocEntry) (hpre : AllocPre L m) :
    SailReaches zesuImage 53 (fun s' => ∃ m', Rel zesuImage m' s' ∧ AllocPost L m m') s :=
  sail_reaches h (AllocF.allocf_spec L m hpc hpre)

/-! ## `allocImage`, for the unconverted plans of `Fn/Scratch` -/

def allocImage : Image := { zesuImage with rodata := [] }

theorem next_allocImage (m : Machine) : next allocImage m = next zesuImage m := rfl

theorem runsIn_text {k : Nat} {m m' : Machine} (h : RunsIn allocImage k m m') :
    RunsIn zesuImage k m m' := by
  induction h with
  | refl => exact .refl
  | step hn _ ih => exact .step (by rw [← next_allocImage]; exact hn) ih

theorem rodata_allocImage (m : Machine) : RodataLoaded allocImage m := fun a b h => by
  simp [allocImage, Image.rodataByte?] at h

end ZesuExec.Fn.Alloc

namespace ZesuExec.Fn
open ZesuExec

/-! ## The proved allocator contract -/

/-- `alt_fl_alloc` meets `AllocContract`: every field proved from the free-list invariant. -/
def Alloc.contract : AllocContract zesuImage where
  Heap := Alloc.Heap
  Priv := Alloc.Priv
  priv_not_live := Alloc.priv_not_live
  heap_frame := Alloc.heap_frame
  live_ok := Alloc.live_ok
  alloc_spec := Alloc.AllocF.allocf_spec
  free_spec := Alloc.FreeF.freef_spec
  Arena := Alloc.Arena
  arena_split := Alloc.arena_split

/-- The start-up machine `Alloc.initM` holds `Heap []` of the instance. -/
theorem Alloc.contract_init : Alloc.contract.Heap [] Alloc.initM :=
  Alloc.init_heap Alloc.init_initM

/-- The instance's private memory at start-up is the arena (free lists, bump words, heap). -/
theorem Alloc.contract_priv_nil {a : Word} (h : Alloc.contract.Priv [] a) : Alloc.Arena a := h.1

/-- `Alloc.initM` with the image's rodata loaded (callers' `Pre` asks `RodataLoaded`). -/
def Alloc.initRoM : Machine :=
  ⟨Alloc.initM.regs, Alloc.initM.pc, fun a => match zesuImage.rodataByte? a.toNat with
    | some b => some (BitVec.ofNat 8 b)
    | none => Alloc.initM.mem a⟩

theorem Alloc.initRo_rodata : RodataLoaded zesuImage Alloc.initRoM := by
  intro a b h
  have ha : a < 2 ^ 64 := by
    have := zesu_rodata_range h; unfold Layout.rodataHi at this; omega
  simp [Alloc.initRoM, Nat.mod_eq_of_lt ha, h]

theorem Alloc.contract_initRo : Alloc.contract.Heap [] Alloc.initRoM :=
  Alloc.heap_frame [] _ _ Alloc.contract_init (fun a ha => by
    have hA := ha.1
    cases hq : zesuImage.rodataByte? a.toNat with
    | none => simp [Alloc.initRoM, hq]
    | some b =>
      have := zesu_rodata_range hq
      unfold Alloc.Arena Alloc.flBase Alloc.posAddr Alloc.heapTop at hA
      unfold Layout.rodataHi at this; omega) (by simp)

end ZesuExec.Fn
