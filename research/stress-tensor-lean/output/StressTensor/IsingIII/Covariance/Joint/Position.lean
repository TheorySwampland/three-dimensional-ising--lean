module

public import StressTensor.IsingIII.Covariance.Joint.Main
import StressTensor.IsingIII.Covariance.Moment
import Mathlib.MeasureTheory.Group.Prod

/-! Replace the base and displacement by the two positions on both
sides of the subtracted vacuum limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {A D : Tensor}

/-- Read the original pair of lattice sites before translating to the origin. -/
def atSites (ν : CriticalState) (ℓ : ℝ × ℝ) (A D : Tensor)
    (H : Point 2 × Point 2 → ℝ) (a : ℝ) (w : Site × Site) : ℝ :=
  (∫ σ, contract (latticeTensor ℓ σ w.1) A * contract (latticeTensor ℓ σ w.2) D
    ∂ν.val.toMeasure) *
      subtracted H (latticePoint a w.1, latticePoint a w.2 - latticePoint a w.1)

theorem atSites_eq (ν : CriticalState) (ℓ : ℝ × ℝ) (A D : Tensor)
    (H : Point 2 × Point 2 → ℝ) (a : ℝ) (w : Site × Site) :
    atSites ν ℓ A D H a w =
      table (latticeCovariance ν ℓ A D) (subtracted H) a (w.1, w.2 - w.1) := by
  have he : latticePoint a (w.2 - w.1) = latticePoint a w.2 - latticePoint a w.1 := by
    funext i
    simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]
  simp only [atSites, covariance_translate, table, he]

/-- Both variables are now actual positions. The diagonal has no
exclusion radius, on the lattice or in the continuum. -/
theorem vacuum_positions (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0)
    (H : Point 2 × Point 2 → ℝ) (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    (∀ a : ℝ, 0 < a → Summable (fun w => |atSites ν ℓ A D H a w|)) ∧
    Integrable (fun p : Point 2 × Point 2 =>
      density C A D (subtracted H) (p.1, p.2 - p.1)) volume ∧
    Tendsto (fun a : ℝ => ∑' w, atSites ν ℓ A D H a w) (𝓝[>] 0)
      (𝓝 (∫ p : Point 2 × Point 2, density C A D (subtracted H) (p.1, p.2 - p.1))) ∧
    Tendsto (fun a : ℝ => ∑' w, |atSites ν ℓ A D H a w|) (𝓝[>] 0)
      (𝓝 (∫ p : Point 2 × Point 2, |density C A D (subtracted H) (p.1, p.2 - p.1)|)) := by
  let e : Site × Site ≃ Site × Site := Equiv.prodShear (Equiv.refl _) Equiv.subRight
  have hmp : MeasurePreserving (MeasurableEquiv.shearSubRight (Point 2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_prod_sub _ _
  obtain ⟨hs, hi, hl, hla⟩ := pair_limit hT.stressTwoPoint hA htA hD htD (controlled_subtracted hh hc)
  have he (a : ℝ) :
      atSites ν ℓ A D H a = table (latticeCovariance ν ℓ A D) (subtracted H) a ∘ e :=
    funext (atSites_eq ν ℓ A D H a)
  refine ⟨fun a ha => ?_, hmp.integrable_comp_of_integrable hi, ?_, ?_⟩
  · rw [he]
    exact e.summable_iff.mpr (hs a ha)
  · rw [← hmp.integral_comp' (density C A D (subtracted H))] at hl
    refine hl.congr fun a => ?_
    rw [he]
    exact (e.tsum_eq _).symm
  · rw [← hmp.integral_comp' (fun p => |density C A D (subtracted H) p|)] at hla
    refine hla.congr fun a => ?_
    rw [he]
    exact (e.tsum_eq (fun w => |table (latticeCovariance ν ℓ A D) (subtracted H) a w|)).symm

end StressTensor.IsingIII.Covariance.Joint
end
