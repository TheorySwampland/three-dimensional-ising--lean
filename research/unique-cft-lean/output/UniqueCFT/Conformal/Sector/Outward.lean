module

public import UniqueCFT.Conformal.Sector.Outside
public import UniqueCFT.Conformal.Sector.Four
public import UniqueCFT.Conformal.Sector.Frame

/-! Additivity for angular changes going outwards from a constant cut.
The identity is pulled back to the original frame before taking a
derivative. Thus there is no chart-dependent regularity requirement
on the vector, and no duality hypothesis for a quadratic cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Sector Geometry.Sector.Outward
open GNS.Spectrum UniqueCFT.Modular.Inclusion UniqueCFT.Entropy.Sector

private theorem boost_inverse {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : H) (M : VonNeumannAlgebra H) (r : ℝ) :
    boostAt Ω M r⁻¹ = (boostAt Ω M r)⁻¹ := by
  by_cases h : StandardAt M Ω
  · rw [boostAt_eq h,boostAt_eq h,Real.log_inv,unitary_neg]
  simp only [boostAt,dite_eq_right h,inv_one]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {c d z : ℝ} {A B : Profile}

theorem outward_four (hc : 0 < c) (h : Outward c d z A B)
    (hd : PositiveCorners (completedGround hμ hR) d) :
    ∀ r : ℝ, 0 < r →
      coneBoost hμ hR (A ⊓ B) r * coneBoost hμ hR A r⁻¹ =
      coneBoost hμ hR B r * coneBoost hμ hR (fun _ => d) r⁻¹ := by
  apply frame_four hμ hR (change hc z (h.left.min h.right) h.both_bound)
    (change hc z h.left h.left_bound) (change hc z h.right h.right_bound)
    (change hc z (F := fun _ => d) continuous_const (fun _ => ⟨h.span,le_rfl⟩))
  intro r hr
  unfold coneBoost
  rw [boost_inverse,boost_inverse]
  exact reverse_four _ h hc hd hr

theorem outward_add (hc : 0 < c) (h : Outward c d z A B)
    (hd : PositiveCorners (completedGround hμ hR) d)
    {ξ : GNS.space R} (hl : Admits (completedGround hμ hR) ξ (fun _ => c))
    (hu : Admits (completedGround hμ hR) ξ (fun _ => d)) :
    let H := reading (completedGround hμ hR) ξ
    H (A ⊓ B) + H (fun _ => d) = H A + H B := by
  have ha := hl.between hu (f := A) (fun y => (h.left_bound y).1) (fun y => (h.left_bound y).2)
  have hb := hl.between hu (f := B) (fun y => (h.right_bound y).1) (fun y => (h.right_bound y).2)
  have hab := hl.between hu (f := A ⊓ B)
    (fun y => (h.both_bound y).1) (fun y => (h.both_bound y).2)
  exact (Regular.four hab ha hb hu (outward_four hμ hR hc h hd)).trans (add_comm _ _)

end UniqueCFT.Modular.Sector
end
