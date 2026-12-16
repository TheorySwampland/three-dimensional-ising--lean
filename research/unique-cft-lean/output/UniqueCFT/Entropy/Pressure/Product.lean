module

public import UniqueCFT.Entropy.Pressure.Model
public import UniqueCFT.Entropy.WordStationary

/-! Product and joint states on the same standard amplification.
This computes the actual mutual information for each commuting partner,
using a single pair of vectors and a single detector chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification MeasureTheory Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H} {n : ℕ}

theorem score_eq_resolvent (hf : Factor F) (hp : Apart F P) {φ : Form H}
    (hφ : ∀ a ∈ F, ∀ b ∈ P, φ (a*b) = expect Ω a * expect Ω b) (t : ℝ) :
    FiniteChain.score (join F P) (expect Ω) φ t = resolvent Ω F P t := by
  let f : Trial F P → ↥(join F P) := fun u => ⟨u.operator,u.operator_mem⟩
  have hs : Function.Surjective f := by
    intro X
    obtain ⟨u,hu⟩ := Trial.exists_operator hf hp X.property
    exact ⟨u,Subtype.ext hu⟩
  unfold FiniteChain.score PulseWord.Algebra.resolvent
  rw [← hs.iSup_comp]
  apply iSup_congr
  intro u
  simp only [f, Trial.objective, expect_star_mul, u.product_value u hp hφ]
  simp only [expect_apply, u.operator_apply]
  rw [show (⟪u.joint Ω, u.joint Ω⟫_ℂ).re = ‖u.joint Ω‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (u.joint Ω),
    show (⟪u.reference Ω, u.reference Ω⟫_ℂ).re = ‖u.reference Ω‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)]

variable (e : Chart F n)

private theorem reference_coefficient (Ω : H) (i j : Fin n)
    (X : H →L[ℂ] H) :
    ⟪reference e Ω i, diag (Fin n) X (reference e Ω j)⟫_ℂ =
      if i = j then (e.spectrum.weights Ω i : ℂ) * expect Ω X else 0 := by
  rw [reference_apply, reference_apply, map_smul, diag_put, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_put_left, put_apply]
  split
  · next h =>
      subst j
      rw [← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show 0 ≤ e.spectrum.weights Ω i from (e.ray i).weight_nonneg Ω)]
      rfl
  · rw [inner_zero_right, mul_zero, mul_zero]

theorem reference_scalar (hd : e.spectrum.Diagonal Ω) (A : Matrix (Fin n) (Fin n) ℂ)
    (X : H →L[ℂ] H) :
    expect (reference e Ω) (scalarBlocks (Aux n H) A * diag (Fin n) (diag (Fin n) X)) =
      expect Ω (e.rep A) * expect Ω X := by
  rw [expect_apply, mul_apply_eq_comp, PiLp.inner_apply, hd _ (e.rep_mem A),
    Spectrum.mix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scalarBlocks, blocks_apply, inner_sum, Finset.sum_eq_single i]
  · rw [smul_apply, one_apply_eq_self, diag_apply, inner_smul_right,
      reference_coefficient, ite_eq_left rfl, e.coeff, ← mul_assoc, mul_comm (A i i)]
  · intro j _ h
    rw [smul_apply, one_apply_eq_self, diag_apply, inner_smul_right,
      reference_coefficient, ite_eq_right h.symm, mul_zero]
  · simp

variable [NeZero n]

theorem reference_product (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω)
    (hp : Apart P F) (A : Carrier n H →L[ℂ] Carrier n H) (ha : A ∈ detector n H)
    (B : Carrier n H →L[ℂ] Carrier n H) (hb : B ∈ physical n P) :
    expect (reference e Ω) (A*B) = expect (joint e Ω) A * expect (joint e Ω) B := by
  have hv : ‖put (0 : Fin n) Ω‖ = 1 := by rw [put_norm, hΩ]
  obtain ⟨C,hC⟩ := (ancillaChart (n := n) hv).surjective ⟨A,ha⟩
  have he : scalarBlocks (Aux n H) C = A :=
    congrArg (fun x : (detector n H).toStarSubalgebra => x.val) hC
  obtain ⟨_, ⟨X,hx,rfl⟩, rfl⟩ := mem_lift.mp hb
  rw [← he, reference_scalar e hd, joint_left, joint_right e Ω (hp hx)]

theorem norm_reference (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω) :
    ‖reference e Ω‖ = 1 := by
  have h := reference_scalar e hd 1 1
  have hA : scalarBlocks (Aux n H) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    have hv : ‖put (0 : Fin n) Ω‖ = 1 := by rw [put_norm, hΩ]
    exact congrArg (fun x : (detector n H).toStarSubalgebra => x.val)
      (map_one (ancillaChart (n := n) hv))
  have hu : expect Ω 1 = 1 := by
    rw [expect_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  rw [hA, one_mul, map_one, hu, one_mul] at h
  change ⟪reference e Ω, reference e Ω⟫_ℂ = 1 at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, one_pow]
  rfl

/-- The score is integrable on the full positive axis. Its integral
is the mutual information of the original finite detector. -/
theorem relative_information (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω)
    (hp : Apart P F) :
    IntegrableOn (Kosaki.integrand (FiniteChain.score (algebra n P)
      (expect (joint e Ω)) (expect (reference e Ω)))) (Ioi 0) ∧
    FiniteChain.relative (algebra n P) (expect (joint e Ω)) (expect (reference e Ω)) =
      mutualInfo Ω F P := by
  have hv : ‖put (0 : Fin n) Ω‖ = 1 := by rw [put_norm, hΩ]
  have ha : Factor (detector n H) := ancilla_factor n hv
  have he : FiniteChain.score (algebra n P) (expect (joint e Ω)) (expect (reference e Ω)) =
      resolvent (joint e Ω) (detector n H) (physical n P) := by
    rw [algebra, ampli, join_comm]
    exact funext (score_eq_resolvent ha (detector_apart n P) (reference_product e hΩ hd hp))
  rw [FiniteChain.relative, he]
  exact ⟨ha.integrable (norm_joint e hΩ) (detector_apart n P), joint_information e hΩ hp⟩

end UniqueCFT.Entropy.Pressure
end
