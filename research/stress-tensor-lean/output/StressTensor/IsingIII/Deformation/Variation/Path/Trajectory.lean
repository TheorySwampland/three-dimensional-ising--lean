module

public import StressTensor.IsingIII.Deformation.Variation.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Group.Bounded

/-! The bounded speed of a compactly supported field gives a common
time interval at every starting point. Lipschitz uniqueness then fixes
stationary points and identifies translated trajectories. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Path

open QFTInfra.Foundation
open scoped NNReal ContDiff

private theorem solution {V : Point 2 → Point 2} {L K : ℝ≥0}
    (hb : ∀ x, ‖V x‖ ≤ L) (hl : LipschitzWith K V) (x : Point 2) :
    ∃ α : ℝ → Point 2, α 0 = x ∧ ∀ t : ℝ, |t| < 1 → HasDerivAt α (V (α t)) t := by
  let τ : Set.Icc (-1 : ℝ) 1 := ⟨0, by simp⟩
  have h : IsPicardLindelof (fun _ => V) τ x L 0 L K :=
    IsPicardLindelof.of_time_independent (fun y _ => hb y) hl.lipschitzOnWith (by simp [τ])
  obtain ⟨α,hα,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α,hα,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  exact (hd t ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

private theorem unique {V : Point 2 → Point 2} {K : ℝ≥0}
    {α β : ℝ → Point 2} {t r : ℝ} (hl : LipschitzWith K V) (ht : |t| < r)
    (hα : ∀ s : ℝ, |s| < r → HasDerivAt α (V (α s)) s)
    (hβ : ∀ s : ℝ, |s| < r → HasDerivAt β (V (β s)) s)
    (he : α 0 = β 0) : α t = β t := by
  have hr := (abs_nonneg t).trans_lt ht
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ)
    (f := α) (g := β) (a := -r) (b := r) (t₀ := 0)
    (fun _ _ => hl.lipschitzOnWith) ⟨neg_lt_zero.mpr hr,hr⟩
    (fun u hu => ⟨hα u (abs_lt.mpr hu),Set.mem_univ _⟩)
    (fun u hu => ⟨hβ u (abs_lt.mpr hu),Set.mem_univ _⟩) he (abs_lt.mp ht)

/-- On one time interval independent of the starting point, the
autonomous solutions preserve equilibria and obey the local group law. -/
theorem trajectory (V : Point 2 → Point 2) (hv : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    ∃ Φ : ℝ → Point 2 → Point 2, (∀ x, Φ 0 x = x) ∧
      (∀ t : ℝ, |t| < 1 → ∀ x, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) ∧
      (∀ t : ℝ, |t| < 1 → ∀ x, V x = 0 → Φ t x = x) ∧
      ∀ t s : ℝ, |t| + |s| < 1 → ∀ x, Φ (t+s) x = Φ t (Φ s x) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp)
  obtain ⟨B,hB⟩ := hv.continuous.bounded_above_of_compact_support hc
  let L : ℝ≥0 := ⟨B, (norm_nonneg _).trans (hB 0)⟩
  choose α hα hd using solution (L := L) hB hK
  refine ⟨fun t x => α x t,hα,fun t ht x => hd x t ht,?_,?_⟩
  · intro t ht x hx
    refine unique (β := fun _ => x) hK ht (hd x) ?_ (hα x)
    intro u _
    rw [hx]
    exact hasDerivAt_const u x
  · intro t s hts x
    refine unique (α := fun u => α x (u+s)) (β := α (α x s)) hK
      (lt_sub_iff_add_lt.mpr hts) ?_ ?_ (by simp [hα])
    · intro u hu
      have h := (abs_add_le u s).trans_lt (lt_sub_iff_add_lt.mp hu)
      exact (hd x (u+s) h).comp_add_const u s
    · exact fun u hu => hd _ u (hu.trans_le (sub_le_self _ (abs_nonneg _)))

end StressTensor.IsingIII.Deformation.Variation.Path
