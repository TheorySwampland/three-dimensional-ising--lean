module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! On a finite-dimensional subspace, finitely many members of a
separating family suffice. No uniform neighborhood across the original
family is needed when the subspace is a radial energy level. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open scoped RealInnerProductSpace

theorem finite_detection {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] (V : ι → E)
    (hV : ∀ x : E, (∀ i, ⟪V i, x⟫ = 0) → x = 0) :
    ∃ s : Finset ι, ∀ x ∈ K, (∀ i ∈ s, ⟪V i, x⟫ = 0) → x = 0 := by
  let := FiniteDimensional.proper_real K
  let U (i : ι) := {x : K | ⟪V i, x.val⟫ ≠ 0}
  have ho (i : ι) : IsOpen (U i) :=
    isOpen_ne_fun (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal) continuous_const
  have hc : Metric.sphere (0 : K) 1 ⊆ ⋃ i, U i := by
    intro x hx
    apply Set.mem_iUnion.mpr
    by_contra hn
    have hz : x = 0 := Subtype.ext (hV x.val fun i => by
      by_contra hi
      exact hn ⟨i, hi⟩)
    simp [hz] at hx
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : K) 1).elim_finite_subcover U ho hc
  refine ⟨s, fun x hx h => ?_⟩
  by_contra hn
  let y : K := ⟨x, hx⟩
  have hy : y ≠ 0 := fun he => hn (congrArg Subtype.val he)
  have hm : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hy
  obtain ⟨i, hi, hne⟩ := Set.mem_iUnion₂.mp (hs hm)
  apply hne
  rw [Submodule.coe_smul, real_inner_smul_right, show y.val = x from rfl, h i hi, mul_zero]

end StressTensor.IsingIII.RadialSpin.Intrinsic
