module

public import UniqueCFT.Conformal.Domain.PlaneProduct

/-! Pulling an unbounded multiplication through the orthogonal
projection onto the time-zero record. It suffices to control its
product with the receiving vector on the full probability space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar
open scoped InnerProductSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [Fact (m ≤ m₀)] [IsFiniteMeasure μ]

/-- Product estimate before projection. It is stated directly in L²
to allow finite sums, weak limits and different cell decompositions. -/
def JointBound (f : Lp ℝ 2 μ) (y : Lp ℂ 2 μ) (B : ℝ) : Prop :=
  ∃ z : Lp ℂ 2 μ, z =ᵐ[μ] (f : Ω → ℝ) • (y : Ω → ℂ) ∧ ‖z‖ ≤ B

theorem projection_conditional (y : Lp ℂ 2 μ) :
    ((lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto y).val =ᵐ[μ] μ[y|m] := by
  have hp := (Lp.memLp y).condExpL2_ae_eq_condExp (𝕜 := ℂ) (Fact.out : m ≤ m₀)
  rw [Lp.toLp_coeFn] at hp
  exact hp

theorem projected {f : Lp ℝ 2 μ} {y : Lp ℂ 2 μ} {B : ℝ}
    (hf : AEStronglyMeasurable[m] f μ) (hb : JointBound f y B) :
    ∃ z : Space m μ, Product f ((lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto y) z ∧ ‖z‖ ≤ B := by
  obtain ⟨z,hz,hb⟩ := hb
  let P := (lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto
  refine ⟨P z, ?_, ((lpMeas ℂ ℂ m 2 μ).norm_orthogonalProjectionOnto_apply_le z).trans hb⟩
  have hi := ((Lp.memLp z).integrable (by norm_num)).congr hz
  have hh := (projection_conditional (m := m) z).trans ((condExp_congr_ae hz).trans
    (condExp_smul_of_aestronglyMeasurable_left hf hi ((Lp.memLp y).integrable (by norm_num))))
  exact hh.trans ((EventuallyEq.rfl (f := (f : Ω → ℝ))).smul
    (projection_conditional (m := m) y).symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E}

/-- Imaginary time is the projection of a receiving reading back to
the initial plane. -/
structure Transfer (S : Heat U) (J : E ≃ₗᵢ[ℂ] Space m μ) (Y : ℝ → E → Lp ℂ 2 μ) : Prop where
  project : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
    J (S.T t x) = (lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto (Y t x)
  contract : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖Y t x‖ ≤ ‖x‖

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
