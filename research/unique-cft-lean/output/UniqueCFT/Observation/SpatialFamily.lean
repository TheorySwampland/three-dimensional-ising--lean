module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! A common finite-dimensional Gaussian observation space for a finite
family of square-integrable real profiles. The construction retains all
Gram entries, also when the profiles have linear dependencies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory
open scoped RealInnerProductSpace

/-- Spatial profiles with a common reference measure. -/
structure SpatialFamily {X : Type*} [MeasurableSpace X] (μ : Measure X) (I : Type*) where
  profile : I → X → ℝ
  mem : ∀ i, MemLp (profile i) 2 μ

namespace SpatialFamily

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} (F : SpatialFamily μ I)

/-- Span in L², so that null sets and redundant signals cause no singularity. -/
def span : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ (Set.range (fun i => (F.mem i).toLp _))

instance : MeasurableSpace F.span := borel _

instance : BorelSpace F.span := ⟨rfl⟩

instance [Finite I] : FiniteDimensional ℝ F.span :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The individual profiles in the common report space. -/
def vector (i : I) : F.span :=
  ⟨(F.mem i).toLp _, Submodule.mem_span_of_mem ⟨i, rfl⟩⟩

theorem vector_ae (i : I) :
    (F.span.subtypeₗᵢ (F.vector i) : X → ℝ) =ᵐ[μ] F.profile i := (F.mem i).coeFn_toLp

theorem vector_inner (i j : I) :
    ⟪F.vector i, F.vector j⟫ = ∫ x, F.profile i x * F.profile j x ∂μ := by
  rw [Submodule.coe_inner]
  change ⟪(F.mem i).toLp _, (F.mem j).toLp _⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(F.mem i).coeFn_toLp, (F.mem j).coeFn_toLp] with x hi hj
  rw [Real.inner_apply, hi, hj]

theorem vector_norm_sq (i : I) : ‖F.vector i‖ ^ 2 = ∫ x, F.profile i x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, F.vector_inner]
  simp only [sq]

theorem vector_orthogonal {i j : I}
    (h : ∀ᵐ x ∂μ, F.profile i x = 0 ∨ F.profile j x = 0) :
    ⟪F.vector i, F.vector j⟫ = 0 := by
  rw [F.vector_inner]
  exact integral_eq_zero_of_ae (h.mono fun _ hx => mul_eq_zero.mpr hx)

end SpatialFamily
end UniqueCFT.Observation
end
