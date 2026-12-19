module

public import Hilbert6.Spectral.SpectralTheorem
public import Hilbert6.Spectral.Unbounded.Composition
public import UniqueCFT.Analysis.Modular.Logarithm.Window

/-! Identification of the bounded real continuous calculus with the
projection-valued integral on the spectrum of the modular transform. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Spectral

open Filter MeasureTheory Hilbert6.Spectral
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (smooth)
open scoped Topology InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a continuous real multiplier on the bounded spectrum, the
projection-valued integral and the continuous functional calculus agree. -/
theorem integral_real {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (g : C(spectrum ℝ A, ℝ)) :
    (spectralMeasure hA).integral (fun s => (g s : ℂ)) = realCalculus hA g := by
  have hm := continuous_mem_FClass hA g
  rw [← borelCalculus_eq_integral hA hm.1]
  refine (hm.2.eq_toOperator fun ξ => (inner_borelCalculus hA hm.1 ξ).symm).trans
    (hm.2.eq_toOperator ?_).symm
  intro ξ
  rw [borelForm, integral_complex_ofReal]
  exact (integral_assocMeasure hA ξ g).symm

/-- The restriction of a continuous real function to the spectrum. -/
theorem integral_cfc {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : Continuous g) :
    (spectralMeasure hA).integral (fun s => (g s.val : ℂ)) = cfc g A := by
  rw [cfc_apply _ _ hA hg.continuousOn]
  exact integral_real hA ⟨fun s => g s.val, hg.comp continuous_subtypeVal⟩

variable (S : StandardSubspace H)

/-- The spectral projections of the bounded modular transform. -/
abbrev pvm : ProjectionValuedMeasure (spectrum ℝ (transform S)) H :=
  spectralMeasure (transform_selfAdjoint S)

/-- The positive multiplier at imaginary rapidity. -/
def weight (α : ℝ) (s : spectrum ℝ (transform S)) : ℂ :=
  ↑(Real.exp (-α * Logarithm.angular s.val))

theorem weight_measurable (α : ℝ) : Measurable (weight S α) := by
  unfold weight Logarithm.angular logRatio
  fun_prop

/-- The unbounded spectral integral, retaining its actual domain. -/
def operator (α : ℝ) : H →ₗ.[ℂ] H :=
  Unbounded.pmapIntegral (pvm S) (weight S α)

theorem selfAdjoint (α : ℝ) : IsSelfAdjoint (operator S α) :=
  Unbounded.isSelfAdjoint_pmapIntegral_of_real (pvm S) (weight_measurable S α)
    fun _ => Complex.ofReal_im _

theorem symmetric (α : ℝ) : Unbounded.IsSymmetric (operator S α) :=
  Unbounded.isSymmetric_pmapIntegral_of_real (pvm S) (weight_measurable S α)
    fun _ => Complex.ofReal_im _

theorem closed (α : ℝ) : (operator S α).IsClosed :=
  (selfAdjoint S α).isClosed

end StressTensor.IsingIII.QuarterTurn.Spectral
end
