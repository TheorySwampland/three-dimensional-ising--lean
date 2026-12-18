module

public import StressTensor.Cone.Bridge
public import StressTensor.Probe.Law
import StressTensor.Separation.Main

/-! The dimension-three shear sector has at most one real direction.
The magnetic witness is used in its own units and the sphere is built
in the variance units of any normalization probe. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {A : WightmanFamily 2}

theorem simple (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (h : IsMagneticCFTLimit ν z η A Δ) : Shear.Simple hμ hcf.1 := by
  apply simple_of_independent hμ hcf h
  intro x y m hx hy hm hi hn hp
  exact Separation.separated_matrix hμ hcf (StressTensor.Probe.dimension_pos h)
    hx hy hm hi hn (region_open 1) (fun _ hz => hz.1) (region_nonempty one_pos) hp

/-- Directly in the variance law supplied by the given magnetic witness,
for every positive null mesh, without selecting the probe or the mesh. -/
theorem simple_on_probe (h : IsMagneticCFTLimit ν z η A Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) :
    Shear.Simple ((StressTensor.Probe.full h p).isSubsequentialScalingLimit ha)
      (StressTensor.Probe.scale h p) :=
  simple ((StressTensor.Probe.full h p).isSubsequentialScalingLimit ha)
    (StressTensor.Probe.conformal h p) h

end StressTensor.Cone
end
