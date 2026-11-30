module

public import NonzeroQFT.InsertionOSSpace
public import NonzeroQFT.TranslationWord
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-! Contraction translations on the common Hilbert completion of the reflected polynomials. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom
open scoped InnerProductSpace NNReal

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

variable {μ : FieldLaw} {m : FieldMirror} {v : Point 2}
variable (D : Datum μ m) (hv : PacketNormal m v) (transverse : P₂ →L[ℝ] Point 2)
  (hy : ∀ y, m.reflect (transverse y) = transverse y)
  (contract : ∀ (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ),
    ‖polynomial D (action (translationWord hv transverse hy t y) P)‖ ≤ ‖polynomial D P‖)

/-- The forward translation on the quotient of finite polynomials is a bounded operator,
since a contraction preserves every polynomial of zero OS norm. -/
def translationState (t : ℝ≥0) (y : P₂) : State D →L[ℂ] State D := by
  let j := translationWord hv transverse hy t y
  let L : State D →ₗ[ℂ] State D := (radical (kernel μ m)).mapQ (radical (kernel μ m))
    (action j) fun P hP => by
      have hP₀ : polynomial D P = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hP
      change action j P ∈ radical (kernel μ m)
      apply (Submodule.Quotient.mk_eq_zero (radical (kernel μ m)) (x := action j P)).mp
      change polynomial D (action j P) = 0
      apply norm_le_zero_iff.mp
      simpa only [hP₀, norm_zero] using contract t y P
  refine L.mkContinuous 1 fun q => ?_
  have hsurj : Function.Surjective (polynomial D) := (radical (kernel μ m)).mkQ_surjective
  obtain ⟨P, rfl⟩ := hsurj q
  change ‖polynomial D (action j P)‖ ≤ 1 * ‖polynomial D P‖
  simpa only [one_mul] using contract t y P

@[simp] theorem translationState_polynomial (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ) :
    translationState D hv transverse hy contract t y (polynomial D P) =
      polynomial D (action (translationWord hv transverse hy t y) P) := rfl

/-- The bounded translations extend to the single OS Hilbert space for this mirror. -/
def translationHilbert (t : ℝ≥0) (y : P₂) : Hilbert D →L[ℂ] Hilbert D :=
  (translationState D hv transverse hy contract t y).completion

@[simp] theorem translationHilbert_polynomial (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ) :
    translationHilbert D hv transverse hy contract t y (polynomial D P : Hilbert D) =
      (polynomial D (action (translationWord hv transverse hy t y) P) : Hilbert D) := by
  rw [translationHilbert, ContinuousLinearMap.completion_apply_coe, translationState_polynomial]

/-- Agreement on the finite reflected polynomials determines a bounded Hilbert operator. -/
theorem hilbert_ext_polynomial {F G : Hilbert D →L[ℂ] Hilbert D}
    (h : ∀ P : Word m →₀ ℂ, F (polynomial D P : Hilbert D) = G (polynomial D P : Hilbert D)) :
    F = G := by
  ext z
  exact (denseRange_polynomial D).induction_on z (isClosed_eq F.continuous G.continuous) h

theorem norm_translationHilbert_apply_le (t : ℝ≥0) (y : P₂) (z : Hilbert D) :
    ‖translationHilbert D hv transverse hy contract t y z‖ ≤ ‖z‖ := by
  let T := translationHilbert D hv transverse hy contract t y
  refine (denseRange_polynomial D).induction_on z
    (isClosed_le (continuous_norm.comp T.continuous) continuous_norm) ?_
  intro P
  simpa only [translationHilbert_polynomial, UniformSpace.Completion.norm_coe] using contract t y P

theorem norm_translationHilbert_le_one (t : ℝ≥0) (y : P₂) :
    ‖translationHilbert D hv transverse hy contract t y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa only [one_mul] using norm_translationHilbert_apply_le D hv transverse hy contract t y z

@[simp] theorem translationHilbert_zero :
    translationHilbert D hv transverse hy contract 0 0 = ContinuousLinearMap.id ℂ (Hilbert D) := by
  apply hilbert_ext_polynomial D
  intro P
  simp

/-- The translation semigroup law holds on all vectors of the common completion. -/
theorem translationHilbert_add (s : ℝ≥0) (x : P₂) (t : ℝ≥0) (y : P₂) :
    translationHilbert D hv transverse hy contract (s + t) (x + y) =
      (translationHilbert D hv transverse hy contract s x).comp
        (translationHilbert D hv transverse hy contract t y) := by
  apply hilbert_ext_polynomial D
  intro P
  simp [action_translationWord_add]

/-- The matrix coefficient of the extended operator is the reflected polynomial Gram form. -/
theorem inner_translationHilbert_polynomial (t : ℝ≥0) (y : P₂) (P Q : Word m →₀ ℂ) :
    ⟪(polynomial D P : Hilbert D),
      translationHilbert D hv transverse hy contract t y (polynomial D Q : Hilbert D)⟫_ℂ =
      gram (kernel μ m) P (action (translationWord hv transverse hy t y) Q) := by
  rw [translationHilbert_polynomial, UniformSpace.Completion.inner_coe, inner_polynomial]

/-- Translating both polynomial vectors moves their normal times into the sum and their
tangential displacements into the difference. -/
theorem inner_translationHilbert_polynomial_pair (s : ℝ≥0) (x : P₂) (t : ℝ≥0) (y : P₂)
    (P Q : Word m →₀ ℂ) :
    ⟪translationHilbert D hv transverse hy contract s x (polynomial D P : Hilbert D),
      translationHilbert D hv transverse hy contract t y (polynomial D Q : Hilbert D)⟫_ℂ =
      ⟪(polynomial D P : Hilbert D), translationHilbert D hv transverse hy contract (s + t) (y - x)
        (polynomial D Q : Hilbert D)⟫_ℂ := by
  simp only [translationHilbert_polynomial, UniformSpace.Completion.inner_coe, inner_polynomial]
  exact gram_translationWord D.stationary hv transverse hy s x t y P Q

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
