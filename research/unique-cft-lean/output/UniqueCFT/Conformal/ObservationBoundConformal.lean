module

public import UniqueCFT.Conformal.ObservationBound
public import UniqueCFT.Conformal.Variation
public import UniqueCFT.Conformal.LowOrderSmeared
import UniqueCFT.Lattice.TwoPoint.Full

/-! For a scale-covariant critical limit, the cosine observation bound
implies conformal covariance of the same field's separated moments. -/

@[expose] public section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

/-- Both strict dimension inequalities come from the lattice estimates. -/
theorem CosineObservationBound.conformal (hb : CosineObservationBound Δ μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  obtain ⟨hlo, hhi⟩ := TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK
  have hw := (hb.vanishing hlo (by linarith)).smeared hμ
  exact (conformal_iff_higher_even_smeared_time_ward hμ hs hK).mpr
    (fun n _ _ => hw n)

end UniqueCFT
