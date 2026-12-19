module

public import StressTensor.IsingIII.WardCharge.Observable.Pair.Product
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import UniqueCFT.Conformal.Radial.Bound
import StressTensor.KernelScale.Unit
import UniqueCFT.Limit.TestChange

/-! First-moment product estimates in the prescribed magnetic law.
A change of field units preserves both local sigma algebras. Thus the
event bound applies to the whole exterior for any positive radial gap. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- Two-sided comparison for local events, transferred from the
variance-normalized scaling limit to the original witness. -/
theorem exists_pair_events (h : IsMagneticCFTLimit ν z μ R Δ) {r s : ℝ} (hgap : r < s) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ E B : Set TemperedField, MeasurableSet[localField (inside r)] E →
      MeasurableSet[localField (outside s)] B →
      μ.toMeasure.real E * μ.toMeasure.real B ≤ D * μ.toMeasure.real (E ∩ B) ∧
      μ.toMeasure.real (E ∩ B) ≤ D * (μ.toMeasure.real E * μ.toMeasure.real B) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨c, hc, hη⟩ := UniqueCFT.exists_full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨D, hD, hpair⟩ := UniqueCFT.Radial.separated_pair (ν := ν)
    (hη.isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩) hgap
  have hp := KernelScale.divide_preserving (μ := μ) hc rfl
  refine ⟨D, hD, ?_⟩
  intro E B hE hB
  have he := localField_le _ E hE
  have hb := localField_le _ B hB
  rw [← hp.measureReal_preimage he.nullMeasurableSet,
    ← hp.measureReal_preimage hb.nullMeasurableSet,
    ← hp.measureReal_preimage (he.inter hb).nullMeasurableSet, Set.preimage_inter]
  exact hpair _ _ (KernelScale.local_multiplier _ c⁻¹ hE) (KernelScale.local_multiplier _ c⁻¹ hB)

/-- One constant works for all real integrable readings of the interior
and exterior records. No boundedness of the readings is needed. -/
theorem exists_pair_bound (h : IsMagneticCFTLimit ν z μ R Δ) {r s : ℝ} (hgap : r < s) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ F G : TemperedField → ℝ,
      Measurable[localField (inside r)] F → Measurable[localField (outside s)] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure →
      Integrable (fun φ => F φ * G φ) μ.toMeasure ∧
      (∫ φ, |F φ * G φ| ∂μ.toMeasure) ≤ D * (∫ φ, |F φ| ∂μ.toMeasure) *
        (∫ φ, |G φ| ∂μ.toMeasure) := by
  obtain ⟨D, hD, he⟩ := exists_pair_events h hgap
  refine ⟨D, hD, fun F G hF hG => ?_⟩
  exact pair_bound_of_events (localField_le _) (localField_le _) (zero_le_one.trans hD)
    (fun E B hE hB => (he E B hE hB).2) hF hG

end StressTensor.IsingIII.WardCharge.Observable
end
