module

public import NonzeroQFT.AngularRectangle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The two middle bounded insertions of the angular matrix element, (A43)–(A46).
The first vector uses the reflected conjugate angle. At a real angle the outer
translations can be absorbed before estimating the two cutoff tails. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Set
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H

/-- The regularized two-insertion matrix element with three translated links. -/
def angularInsertion (v w : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → Op) (A : Op) (z : ℂ) : ℂ :=
  inner ℂ (v (-conj z)) (Q₁ z (A (Q₂ z (A (Q₃ z (w z))))))

/-- The two conjugations, on the input angle and on the first inner-product
argument, give a holomorphic bounded-insertion matrix element. -/
theorem differentiableAt_angularInsertion {v w : ℂ → H} {Q₁ Q₂ Q₃ : ℂ → Op}
    (A : Op) {z : ℂ} (hv : DifferentiableAt ℂ v (-conj z)) (hw : DifferentiableAt ℂ w z)
    (h₁ : DifferentiableAt ℂ Q₁ z) (h₂ : DifferentiableAt ℂ Q₂ z) (h₃ : DifferentiableAt ℂ Q₃ z) :
    DifferentiableAt ℂ (angularInsertion v w Q₁ Q₂ Q₃ A) z := by
  let R : ℂ →L⋆[ℂ] ℂ := -(starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  have hleft : DifferentiableAt ℂ (fun u => innerSL ℂ (v (-conj u))) z :=
    hv.comp_semilinear₂ (innerSL ℂ) R
  apply hleft.clm_apply
  exact h₁.clm_apply (A.differentiableAt.comp z
    (h₂.clm_apply (A.differentiableAt.comp z (h₃.clm_apply hw))))

private theorem norm_apply_of_contraction (T : Op) (hT : ‖T‖ ≤ 1) (x : H) : ‖T x‖ ≤ ‖x‖ :=
  (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

/-- The closed-rectangle bound uses only contraction of the links and the two
endpoint norms; its power of the cutoff is independent of the order of the field moment. -/
theorem norm_angularInsertion_le {v w : ℂ → H} {Q₁ Q₂ Q₃ : ℂ → Op} (A : Op) (z : ℂ)
    (h₁ : ‖Q₁ z‖ ≤ 1) (h₂ : ‖Q₂ z‖ ≤ 1) (h₃ : ‖Q₃ z‖ ≤ 1) :
    ‖angularInsertion v w Q₁ Q₂ Q₃ A z‖ ≤ ‖v (-conj z)‖ * ‖w z‖ * ‖A‖^2 := by
  apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
  calc
    _ ≤ ‖v (-conj z)‖ * (‖A‖ * (‖A‖ * ‖w z‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_apply_of_contraction _ h₁ _).trans
      apply (A.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_apply_of_contraction _ h₂ _).trans
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_apply_of_contraction _ h₃ _) (norm_nonneg _))
    _ = _ := by ring

theorem angularInsertion_cutoff_rectangle {v w : ℂ → H} {Q₁ Q₂ Q₃ : ℂ → Op}
    {A B : Op} {R : ℝ} (z : ℂ) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ 2*R)
    (h₁ : ‖Q₁ z‖ ≤ 1) (h₂ : ‖Q₂ z‖ ≤ 1) (h₃ : ‖Q₃ z‖ ≤ 1) :
    ‖angularInsertion v w Q₁ Q₂ Q₃ B z - angularInsertion v w Q₁ Q₂ Q₃ A z‖ ≤
      (5 * ‖v (-conj z)‖ * ‖w z‖) * R^2 := by
  apply (norm_sub_le ..).trans
  calc
    _ ≤ ‖v (-conj z)‖ * ‖w z‖ * (2*R)^2 + ‖v (-conj z)‖ * ‖w z‖ * R^2 := by
      apply add_le_add
      · exact (norm_angularInsertion_le B z h₁ h₂ h₃).trans (by gcongr)
      · exact (norm_angularInsertion_le A z h₁ h₂ h₃).trans (by gcongr)
    _ = _ := by ring

/-- With the outer links absorbed into the real endpoint vectors, self-adjointness
places each difference of cutoffs on an endpoint. Only one cutoff norm remains in
each summand. -/
theorem norm_two_insertions_sub_le [CompleteSpace H] {A B : Op} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (Q : Op) (hQ : ‖Q‖ ≤ 1) (v w : H) :
    ‖inner ℂ v (B (Q (B w))) - inner ℂ v (A (Q (A w)))‖ ≤
      ‖(B-A) v‖ * (‖B‖ * ‖w‖) + (‖A‖ * ‖v‖) * ‖(B-A) w‖ := by
  have hdiff : inner ℂ v (B (Q (B w))) - inner ℂ v (A (Q (A w))) =
      inner ℂ ((B-A) v) (Q (B w)) + inner ℂ (A v) (Q ((B-A) w)) := by
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
    have symm (C : Op) (hc : IsSelfAdjoint C) (x y : H) : inner ℂ (C x) y = inner ℂ x (C y) := hc.isSymmetric x y
    rw [symm B hB v (Q (B w)), symm A hA v (Q (A w))]
    abel
  rw [hdiff]
  apply (norm_add_le ..).trans
  apply add_le_add
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans <| mul_le_mul_of_nonneg_left
      ((norm_apply_of_contraction _ hQ _).trans (B.le_opNorm _)) (norm_nonneg _)
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans <| mul_le_mul (A.le_opNorm _)
      (norm_apply_of_contraction _ hQ _) (norm_nonneg _) (by positivity)

/-- The (A36) tails at the two real endpoints yield the (A46) bottom estimate for the
actual bounded-operator expression after absorbing the real outer links. -/
theorem angularInsertion_cutoff_bottom [CompleteSpace H] {v w : ℂ → H} {Q₁ Q₂ Q₃ : ℂ → Op}
    {A B : Op} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (x : ℝ)
    {R M T : ℝ} (hA' : ‖A‖ ≤ R) (hB' : ‖B‖ ≤ 2*R)
    (hQ : ‖Q₂ x‖ ≤ 1)
    (hv : ‖(Q₁ x).adjoint (v (-x))‖ ≤ M) (hw : ‖Q₃ x (w x)‖ ≤ M)
    (htv : ‖(B-A) ((Q₁ x).adjoint (v (-x)))‖ ≤ T)
    (htw : ‖(B-A) (Q₃ x (w x))‖ ≤ T) :
    ‖angularInsertion v w Q₁ Q₂ Q₃ B x - angularInsertion v w Q₁ Q₂ Q₃ A x‖ ≤ 3*M*R*T := by
  simp only [angularInsertion, Complex.conj_ofReal, ← (Q₁ (x : ℂ)).adjoint_inner_left]
  apply (norm_two_insertions_sub_le hA hB _ hQ _ _).trans
  have hM := (norm_nonneg _).trans hw
  have hT := (norm_nonneg _).trans htw
  have hR := (norm_nonneg _).trans hA'
  calc
    _ ≤ T * (2*R*M) + (R*M) * T := by gcongr
    _ = _ := by ring

end NonzeroQFT
end
