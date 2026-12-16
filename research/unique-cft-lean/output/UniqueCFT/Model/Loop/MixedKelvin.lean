module

public import UniqueCFT.Model.Loop.MixedMotion
public import UniqueCFT.Conformal.Planar.Mixed.Kelvin

/-! The completed mixed plane transforms by one inversion unitary
even when one of the two windows contains the pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Entropy Entropy.Planar Entropy.Pulse Spectrum Coupling Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {Δ : ℝ}

theorem mixed_kelvin (hcf : IsConformalField μ Δ) :
    ∃ u : Motion (space R), u (vacuum R) = vacuum R ∧ ∀ U V : Set ℂ,
      (∀ z : ℂ, z ≠ 0 → (z ∈ V ↔ Geometry.Kelvin.inv z ∈ U)) →
      (IsOpen U → IsOpen V → planeNet (completedGround hμ hR).net V =
        conjugate u (planeNet (completedGround hμ hR).net U)) ∧
      (CurveCover (frontier U) → CurveCover (frontier V) →
        diagonal hμ hR V = conjugate u (diagonal hμ hR U)) := by
  let D := canonical (ν := ν) hμ
  obtain ⟨u,hu,hm⟩ := Kelvin.mixed_motion hμ D hcf
  exact ⟨_,vacuum_move hμ hR hu,fun U V he =>
    ⟨fun ho hv => plane_move hμ hR D ho hv ((hm U V he).1 ho hv),
      fun hc hd => diagonal_move hμ hR ((hm U V he).2 hc hd)⟩⟩

end UniqueCFT.GNS
end
