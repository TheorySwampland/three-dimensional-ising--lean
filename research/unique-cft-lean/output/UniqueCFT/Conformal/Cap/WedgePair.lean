module

public import UniqueCFT.Conformal.Cap.WedgeSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Antipodal pairing of physical modular readings. At equal thresholds
the base wedges are commutants. At unequal thresholds the two displacements
read the energy in two complementary future null directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Geometry Geometry.Sector Entropy.Sector Diamond.Domain GNS.Spectrum
open scoped InnerProductSpace Real

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {ξ : GNS.space R}

abbrev wedgeValue (ξ : GNS.space R) (s b θ : ℝ) :=
  value (GNS.vacuum R) ξ (face hμ hR s b θ)

theorem wedge_delta {s b θ : ℝ}
    (h : Regular (GNS.vacuum R) ξ (face hμ hR s s θ))
    (k : Regular (GNS.vacuum R) ξ (face hμ hR s b θ))
    (hx : ξ ∈ (GNS.timeGroup R (ray θ)).generatorDomain) :
    wedgeValue hμ hR ξ s b θ - wedgeValue hμ hR ξ s s θ =
      (s-b) * (⟪ξ,energy (GNS.timeGroup R (ray θ)) ξ⟫_ℂ).re := by
  rw [← neg_sub b s]
  apply translated_value (ray_future θ) h k _ hx
  · rw [face_ray,add_sub_cancel]
  · intro t ht
    rw [face_ray]
    exact (completedGround hμ hR).net.mono fun _ hx =>
      ⟨hx.1,(le_add_of_nonneg_right ht).trans_lt hx.2⟩

theorem wedge_pair {s b : ℝ}
    (hr : ∀ u θ, Regular (GNS.vacuum R) ξ (face hμ hR s u θ))
    (hx : ξ ∈ (GNS.timeGroup R Diamond.time).generatorDomain) (θ : ℝ) :
    wedgeValue hμ hR ξ s b θ + wedgeValue hμ hR ξ s b (θ+π) =
      (s-b) * (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re := by
  have h₀ : wedgeValue hμ hR ξ s s θ + wedgeValue hμ hR ξ s s (θ+π) = 0 := by
    unfold wedgeValue
    rw [← wedge_duality]
    exact value_complement (hr _ _) (by rw [wedge_duality]; exact hr _ _)
  have hg (φ : ℝ) := (spacetime_control R (ray φ) hx).1
  have he := (add_direction R (hg θ) (hg (θ+π))).2
  rw [ray_add] at he
  rw [he,inner_add_right,Complex.add_re,mul_add,← wedge_delta hμ hR (hr _ _) (hr _ _) (hg θ),
    ← wedge_delta hμ hR (hr _ _) (hr _ _) (hg (θ+π))]
  linarith only [h₀]

end UniqueCFT.Cap
end
