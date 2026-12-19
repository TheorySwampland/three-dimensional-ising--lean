module

public import StressTensor.IsingIII.EvenCurrent.Lowest.Simple
public import StressTensor.IsingIII.RadialSpin.Odd.Magnet.Main

/-! Simplicity of the magnetic energy level in the actual probe law.
All scaling and spin operations use the same variance normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open MeasureTheory UniqueCFT.Radial UniqueCFT.Signed
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Odd (magnet magnet_facts magnet_ne_zero)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}

private theorem odd_centered {p : NormalizationTest} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {x : Space μ} (ho : spin hμ x = -x) :
    (∫ ω, x.val ω ∂μ.toMeasure) = 0 := by
  have hl : Lifted (fun ω : TemperedField => -ω) μ.toMeasure μ.toMeasure
      (spin hμ x).val x.val :=
    ⟨(Lp.memLp x.val).aestronglyMeasurable, spinLp_ae hμ _⟩
  have he := hl.integral (neg_preserving hμ)
  rw [mean_vacuum, mean_vacuum, ho, inner_neg_left] at he
  rw [mean_vacuum]
  exact neg_eq_self.mp he

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {x : Space (Probe.law η p)}

include ha

private theorem centered_lowest (hx : Mode (Probe.scale h p) Δ x)
    (hx₀ : (∫ ω, x.val ω ∂(Probe.law η p).toMeasure) = 0) :
    x = (⟪x, magnet h p⟫ / ‖magnet h p‖ ^ 2) • magnet h p := by
  obtain ⟨K, hK, _, _⟩ := Probe.kernel h p
  have hm := (magnet_facts h p ha).2.2.1
  exact Lowest.simple (ν := ν) ((Probe.full h p).isSubsequentialScalingLimit ha)
    hK hx hm hx₀ (hm.mean_zero (Probe.dimension_pos h)) (magnet_ne_zero h p ha)

/-- The whole level at the strictly positive magnetic dimension is a
single line, with its coefficient fixed by orthogonal projection. -/
theorem magnetic_lowest (hx : Mode (Probe.scale h p) Δ x) :
    x = (⟪x, magnet h p⟫ / ‖magnet h p‖ ^ 2) • magnet h p :=
  centered_lowest h p ha hx (hx.mean_zero (Probe.dimension_pos h))

/-- In particular, every spin-odd magnetic mode is a scalar multiple of
the magnetic point vector belonging to this very same scaling witness. -/
theorem odd_lowest (hx : Mode (Probe.scale h p) Δ x)
    (ho : spin ((Probe.full h p).isSubsequentialScalingLimit ha) x = -x) :
    ∃ c : ℝ, x = c • magnet h p :=
  ⟨_, centered_lowest h p ha hx
    (odd_centered (ν := ν) ((Probe.full h p).isSubsequentialScalingLimit ha) ho)⟩

end StressTensor.IsingIII.EvenCurrent
end
