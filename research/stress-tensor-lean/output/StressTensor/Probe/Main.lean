module

public import StressTensor.Probe.Law
public import StressTensor.Joint.Probe

/-! One magnetic witness supplies a conformal variance law together with
all point representatives and the matching pinched-pair normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint (probeScale MagneticFamily ShellData PairTest ShellLaw)
open UniqueCFT.Radial (Ambient)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    (p : NormalizationTest)

include h

theorem family : ∃ V, MagneticFamily ν p (law μ p) z V :=
  Joint.magnetic_family h (full h p) (scale h p)

/-- The probe may be fixed independently of the mesh, all observation
centres, the tensor polarizations and their chosen frame. -/
theorem exists_family :
    ∃ η : FieldLaw, IsFullScalingLimit ν p η ∧ IsConformalField η Δ ∧
      ∃ V, MagneticFamily ν p η z V :=
  ⟨law μ p, full h p, conformal h p, family h p⟩

theorem exists_probe :
    ∃ (p : NormalizationTest) (η : FieldLaw), IsFullScalingLimit ν p η ∧
      IsConformalField η Δ ∧ ∃ V, MagneticFamily ν p η z V := by
  obtain ⟨q⟩ := (inferInstance : Nonempty NormalizationTest)
  exact ⟨q, exists_family h q⟩

/-- These representatives are uniquely determined at every positive
radius. Values at nonpositive radii never occur in a shell limit. -/
def representative (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    Point 2 → ℝ → Ambient (law μ p) :=
  Classical.choose (family h p)

theorem representative_family : MagneticFamily ν p (law μ p) z (representative h p) :=
  Classical.choose_spec (family h p)

theorem representative_unique {V : Point 2 → ℝ → Ambient (law μ p)}
    (hv : MagneticFamily ν p (law μ p) z V) (x : Point 2) {ρ : ℝ} (hρ : 0 < ρ) :
    V x ρ = representative h p x ρ :=
  Joint.MagneticAt.unique (full h p) (hv x ρ hρ).2 (representative_family h p x ρ hρ).2

theorem representative_shell (x : Point 2) : ShellLaw x (representative h p x) :=
  (representative_family h p).law (full h p) (scale h p) x

theorem pair_test {D : ShellData η} (hl : IsFullScalingLimit ν p η)
    (hv : MagneticFamily ν p η z D.magnetic) :
    PairTest (of_full h p hl).2 D (probeScale μ p)⁻¹ :=
  hv.pair_test h hl (of_full h p hl).1.1 (of_full h p hl).2

theorem representative_pair {D : ShellData (law μ p)}
    (he : D.magnetic = representative h p) :
    PairTest (magnetic h p) D (probeScale μ p)⁻¹ :=
  pair_test h p (full h p) (by rw [he]; exact representative_family h p)

/-- A single full-law hypothesis pins down all scalar factors needed
for passing from a magnetic pair in variance units to the prescribed
physical field. The tensor part of the shell data is arbitrary. -/
theorem baseline :
    ∃ (η : FieldLaw) (V : Point 2 → ℝ → Ambient η) (hm : Lower.Magnetic η Δ),
      IsFullScalingLimit ν p η ∧ IsConformalField η Δ ∧ MagneticFamily ν p η z V ∧
      0 < probeScale μ p ∧ 0 < Δ ∧
      (∀ x, ShellLaw x (V x)) ∧
      (∀ D : ShellData η, D.magnetic = V → PairTest hm D (probeScale μ p)⁻¹) :=
  ⟨law μ p, representative h p, magnetic h p, full h p, conformal h p,
    representative_family h p, probeScale_pos h p, dimension_pos h, representative_shell h p,
    fun _ => representative_pair h p⟩

end StressTensor.Probe
end
