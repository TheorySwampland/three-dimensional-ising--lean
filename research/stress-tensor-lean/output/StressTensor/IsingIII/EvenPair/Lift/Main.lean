module

public import StressTensor.IsingIII.EvenPair.Lift.Sequence
import StressTensor.IsingIII.EvenPair.Truncate.Main

/-! Local two-center representatives for the compressed positive-time
point family. The actual magnetic logarithmic cutoffs give the required
vacuum approximation in the original representation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter Metric Set UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Radial (insideAt)
open UniqueCFT.Entropy.Planar (Records)
open RealTime (Bulk record record_mono above)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)
    (hP : IsSelfAdjoint P) (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (hL : Generation.Wedge.Lifts R P)
    (hT : ∀ t : ℝ, 0 ≤ t → ∀ x, P ((timeHeat R).T t x) = (timeHeat R).T t (P x))
    {K : CorrelationKernel} {X Y : Plane.Place}

include h hP hv hL hT

/-- One sequence of local bulk readings realizes the entire projected
heated pair at distinct spatial points. -/
theorem exists_lifted_wave (hK : RepresentsSeparatedMoments (Probe.law μ p) K)
    (hxy : X ≠ Y) :
    ∃ W : ℕ → Bulk (Probe.law μ p), ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ n in atTop, W n ∈ record (Probe.law μ p)
        (insideAt (Plane.join 0 X) (128 * HeatField.scale n) ∪
          insideAt (Plane.join 0 Y) (128 * HeatField.scale n)) ∧
        ‖W n‖ ≤ C * (Plane.logHeight K (HeatField.scale n)^2 + 1)) ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun n => wave M hμ t (W n)) atTop
        (𝓝 (P (Point.point M hμ F t X Y))) := by
  let D := Entropy.Planar.canonical (ν := ν) hμ
  obtain ⟨A, B, hA, hB, ha, hb, he⟩ := Truncate.exists_pair M hμ F hK D X Y
  exact exists_lifted_wave_of_approximation h M hμ F P hP hv hL hT D hxy hA hB ha hb he

#check @exists_lifted_wave
#print axioms exists_lifted_wave

end StressTensor.IsingIII.EvenPair
end
