module

public import UniqueCFT.Geometry.Sector.Transfer.Flatten
public import UniqueCFT.Conformal.Modular.Sector.Exhaustion
public import UniqueCFT.Conformal.Sector.Four
public import UniqueCFT.Conformal.Sector.Frame

/-! Scalar four-corner identities on either orientation of the cut.
For a change of frame, the unitary equality is pulled back before the
original vector is tested against any generator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.Sector.Transfer
open UniqueCFT.Modular.Inclusion Entropy.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {ξ : E} {A B C D : Profile} {c t z : ℝ}

/-- All quadratic roofs, with a common vertical cutoff at each roof. -/
def AllCorners (G : Ground E) : Prop :=
  ∀ {c t z : ℝ}, 0 < c → 0 < t → ∀ {A B C D}, Corners c t z A B C D →
    ∀ {r : ℝ}, 0 < r → Identity G t⁻¹ A B C D r

private theorem inverse (Ω : E) (M : VonNeumannAlgebra E) (r : ℝ) :
    boostAt Ω M r⁻¹ = (boostAt Ω M r)⁻¹ := by
  by_cases h : StandardAt M Ω
  · rw [boostAt_eq h,boostAt_eq h,Real.log_inv,unitary_neg]
  simp only [boostAt,dite_eq_right h,inv_one]

theorem AllCorners.scalar (h : AllCorners G) (hc : 0 < c) (ht : 0 < t)
    (k : EitherCorners c t z A B C D)
    (ha : Regular G.vacuum ξ (G.net.alg (sector A t⁻¹)))
    (hb : Regular G.vacuum ξ (G.net.alg (sector B t⁻¹)))
    (hp : Regular G.vacuum ξ (G.net.alg (sector C t⁻¹)))
    (hd : Regular G.vacuum ξ (G.net.alg (sector D t⁻¹))) :
    truncated G ξ A t⁻¹ + truncated G ξ D t⁻¹ =
      truncated G ξ B t⁻¹ + truncated G ξ C t⁻¹ := by
  rcases k with k|k
  · refine (Regular.four ha hb hp hd ?_).trans (add_comm _ _)
    intro r hr
    rw [inverse,inverse]
    exact h hc ht k hr
  · apply Regular.four ha hp hb hd
    intro r hr
    rw [inverse,inverse]
    exact h hc ht k hr

open GNS.Spectrum

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {m : ℝ} {F P Q S : Profile}

theorem AllCorners.frame (h : AllCorners (completedGround hμ hR))
    (hc : 0 < c) (ht : 0 < t) (k : EitherCorners c t z A B C D)
    (ha : FrameChange m F A) (hb : FrameChange m P B)
    (hp : FrameChange m Q C) (hd : FrameChange m S D)
    (ea : sector A t⁻¹ = cone A) (eb : sector B t⁻¹ = cone B)
    (ec : sector C t⁻¹ = cone C) (ed : sector D t⁻¹ = cone D)
    {ξ : GNS.space R}
    (hf : Admits (completedGround hμ hR) ξ F)
    (hP : Admits (completedGround hμ hR) ξ P)
    (hQ : Admits (completedGround hμ hR) ξ Q)
    (hs : Admits (completedGround hμ hR) ξ S) :
    reading (completedGround hμ hR) ξ F + reading (completedGround hμ hR) ξ S =
      reading (completedGround hμ hR) ξ P + reading (completedGround hμ hR) ξ Q := by
  rcases k with k|k
  · refine (Regular.four hf hP hQ hs (frame_four hμ hR ha hb hp hd ?_)).trans (add_comm _ _)
    intro r hr
    unfold coneBoost
    rw [inverse,inverse,← ea,← eb,← ec,← ed]
    exact h hc ht k hr
  · apply Regular.four hf hQ hP hs
    apply frame_four hμ hR ha hp hb hd
    intro r hr
    unfold coneBoost
    rw [inverse,inverse,← ea,← eb,← ec,← ed]
    exact h hc ht k hr

end UniqueCFT.Modular.Sector
end
