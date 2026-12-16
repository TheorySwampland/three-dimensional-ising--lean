module

public import UniqueCFT.Entropy.Pressure.Relative
public import UniqueCFT.Entropy.Pressure.Approximation.Bounds

/-! Monotonicity of the vector-state relative entropy under
restriction to a subalgebra. Finiteness passes in the same direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra Approximation MeasureTheory Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H}

theorem value_mono (h : N ≤ M) (Ω ψ : H) {t : ℝ} (ht : 0 < t) :
    value N Ω ψ t ≤ value M Ω ψ t := by
  rw [value_eq]
  exact ciSup_le fun X => direct_le M Ω ψ ht (⟨X.val,h X.property⟩ : M)

theorem FiniteD.mono (hi : FiniteD M Ω ψ) (hu : ‖Ω‖ = 1) (hx : ‖ψ‖ = 1) (h : N ≤ M) :
    FiniteD N Ω ψ := by
  refine hi.mono_nonneg ((integrand_continuousOn N Ω ψ).aestronglyMeasurable measurableSet_Ioi)
    ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrand_nonneg N hu hx ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_le_sub (value_mono h Ω ψ ht) le_rfl

theorem FiniteD.le (hi : FiniteD M Ω ψ) (hj : FiniteD N Ω ψ) (h : N ≤ M) :
    D N Ω ψ ≤ D M Ω ψ :=
  setIntegral_mono_on hj hi measurableSet_Ioi fun _ ht => sub_le_sub (value_mono h Ω ψ ht) le_rfl

end UniqueCFT.Entropy.Pressure
end
