import ZesuExec.Vc.SoundRec

/-!
# `vc_sound_rec` with the runs evaluated over a sub-image

`vc_sound_rec_of ev hev P`: `Vc.vc_sound_rec` for a recursive plan over an arbitrary image `img`
whose runs are evaluated over `ev`, a sub-image of `img` (the function's own image), as
`Vc.vc_sound_of` does for a `Plan` (programme plan S38.5). The same strong induction on the
budget, with `Sym.run_sound_of_sub` for `Sym.run_sound`.
-/

namespace ZesuExec.Fn.SszRoot
open ZesuExec ZesuExec.Sym ZesuExec.Vc

variable {σ : Type} {img : Image}

theorem vc_sound_rec_of (ev : Image) (hev : ev.Sub img) (P : PlanR σ img)
    (hruns : ∀ i (h : i < P.cuts.length),
      run ev (P.cuts.map (·.pc)) P.fuel P.cuts[i].pc P.cuts[i].S = some (P.leaves i))
    (hpos : ∀ i (h : i < P.cuts.length), ∀ l ∈ P.leaves i, P.cuts[i].S.steps < l.S.steps)
    (hcut : ∀ c ∈ P.cuts, CutOK P.toPlan c)
    (hleaf : ∀ i (h : i < P.cuts.length), ∀ l ∈ P.leaves i, LeafGoalR P P.cuts[i] l) :
    ∀ c ∈ P.cuts, ∀ g m, c.A g m → Reaches img (c.budget g m) (P.Post g) m := by
  suffices H : ∀ n, ∀ c ∈ P.cuts, ∀ g m, c.A g m → c.budget g m = n →
      Reaches img n (P.Post g) m from
    fun c hc g m hA => H _ c hc g m hA rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hc g m hA hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨hwf, hm, hro, hpc⟩ := hcut _ hc g m hA
  obtain ⟨l, hl, hconds, hrun⟩ := run_sound_of_sub hev (hruns i hi) hwf hm hpc hro
  obtain ⟨hob, hbud, hexit⟩ := hleaf i hi l hl g m hA hconds
  obtain ⟨m', hr, hm', he, hso⟩ := hrun hob
  have hp := hpos i hi l hl
  have hx := hexit m' hm' he hso
  rw [hb] at hbud hx
  generalize hs : l.S.steps - P.cuts[i].S.steps = s at hr hbud hx
  have hs0 : 0 < s := by omega
  have done : ∀ k m₂, RunsIn img k m' m₂ → k ≤ n - s → P.Post g m₂ →
      Reaches img n (P.Post g) m :=
    fun k m₂ hk hle hQ => ⟨s + k, m₂, by omega, hr.trans hk, hQ⟩
  have atCut : ∀ c' ∈ P.cuts, ∀ m₁, c'.A g m₁ → ∀ k₀, RunsIn img k₀ m' m₁ →
      k₀ + c'.budget g m₁ ≤ n - s → Reaches img n (P.Post g) m := by
    intro c' hc' m₁ hA' k₀ hk₀ hle
    obtain ⟨k, m₂, hk, hr₂, hQ⟩ := ih (c'.budget g m₁) (by omega) c' hc' g m₁ hA' rfl
    exact done (k₀ + k) m₂ (hk₀.trans hr₂) (by omega) hQ
  have call : ∀ r, (∃ k x, P.callee r = some k ∧ m'.pc.toNat = k.entry ∧ k.Pre g x m' ∧
      ∀ m'', k.Post g x m' m'' → ∃ c' ∈ P.cuts, c'.pc = r ∧ m''.pc.toNat = r ∧ c'.A g m'' ∧
        k.bound + c'.budget g m'' ≤ n - s) → Reaches img n (P.Post g) m := by
    rintro r ⟨k, x, -, hpc', hpre, hpost⟩
    obtain ⟨k₁, m₁, hk₁, hr₁, hP⟩ := k.spec g x m' hpc' hpre
    obtain ⟨c', hc', -, -, hA', hle⟩ := hpost m₁ hP
    exact atCut c' hc' m₁ hA' k₁ hr₁ (by omega)
  have self : ∀ r, SelfGoal P g m' (n - s) r → Reaches img n (P.Post g) m := by
    rintro r ⟨c₀, hc₀, g', hA₀, hb₀, hpost⟩
    obtain ⟨k₁, m₁, hk₁, hr₁, hP⟩ := ih (c₀.budget g' m') (by omega) c₀ hc₀ g' m' hA₀ rfl
    obtain ⟨c', hc', -, hA', hle⟩ := hpost k₁ m₁ hr₁ hk₁ hP
    exact atCut c' hc' m₁ hA' k₁ hr₁ (by omega)
  have dcall : ∀ r, DGoal P g m' (n - s) r → Reaches img n (P.Post g) m := by
    rintro r ⟨k, -, hpc', x, hpre, hpost⟩
    obtain ⟨k₁, m₁, hk₁, hr₁, hP⟩ := k.spec g x m' hpc' hpre
    obtain ⟨c', hc', -, hA', hle⟩ := hpost k₁ m₁ hr₁ hk₁ hP
    exact atCut c' hc' m₁ hA' k₁ hr₁ (by omega)
  rcases hx with hx | hx
  · cases hE : l.exit with
    | ret t => rw [hE] at hx; exact done 0 m' .refl (Nat.zero_le _) hx
    | «at» pc =>
      rw [hE] at hx
      cases ht : P.tail pc with
      | some k =>
        simp only [ExitGoal, ht] at hx
        obtain ⟨x, hpc', hpre, hbd, hpost⟩ := hx
        obtain ⟨k₁, m₁, hk₁, hr₁, hP⟩ := k.spec g x m' hpc' hpre
        exact done k₁ m₁ hr₁ (by omega) (hpost m₁ hP)
      | none =>
        simp only [ExitGoal, ht] at hx
        obtain ⟨c', hc', -, hA', hle⟩ := hx
        exact atCut c' hc' m' hA' 0 .refl (by omega)
    | jumpInd t =>
      rw [hE] at hx
      obtain ⟨c', hc', -, hA', hle⟩ := hx
      exact atCut c' hc' m' hA' 0 .refl (by omega)
    | call t r => rw [hE] at hx; exact call r hx
    | callInd t r => rw [hE] at hx; exact call r hx
  · cases hE : l.exit with
    | call t r => rw [hE] at hx; exact hx.elim (self r) (dcall r)
    | callInd t r => rw [hE] at hx; exact hx.elim (self r) (dcall r)
    | ret t => rw [hE] at hx; exact hx.elim
    | «at» pc => rw [hE] at hx; exact hx.elim
    | jumpInd t => rw [hE] at hx; exact hx.elim

end ZesuExec.Fn.SszRoot
