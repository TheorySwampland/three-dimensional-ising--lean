module

public import UniqueCFT.Entropy.WordProduct

/-!
# Minimal projections in concrete matrix algebras

The range of a minimal projection may have multiplicity on the ambient
Hilbert space. Only the corner in its own algebra is required to be
one-dimensional. This gives the exchange identity for two different
families of minimal projections.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {a : H →L[ℂ] H}

/-- The vector functional, complex-linear in the tested operator. -/
def expect (v : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun x := inner ℂ v (x v)
  map_add' x y := inner_add_right v (x v) (y v)
  map_smul' r x := inner_smul_right v (x v) r

omit [CompleteSpace H] in
theorem expect_apply (v : H) (x : H →L[ℂ] H) :
    expect v x = inner ℂ v (x v) := rfl

theorem expect_star_mul (v : H) (x y : H →L[ℂ] H) :
    expect v (star x * y) = inner ℂ (x v) (y v) :=
  ContinuousLinearMap.adjoint_inner_right x v (y v)

theorem expect_star (v : H) (x : H →L[ℂ] H) : expect v (star x) = star (expect v x) := by
  rw [expect_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    expect_apply]
  exact (inner_conj_symm _ _).symm

/-- A nonzero minimal projection relative to the algebra `A`. -/
structure Ray (A : VonNeumannAlgebra H) where
  p : H →L[ℂ] H
  mem : p ∈ A
  self : star p = p
  idem : p * p = p
  ne : p ≠ 0
  corner : ∀ x ∈ A, ∃ c : ℂ, p * x * p = c • p

namespace Ray

variable (r s : Ray A)

theorem exists_unit : ∃ v : H, ‖v‖ = 1 ∧ r.p v = v := by
  have h : ∃ v, r.p v ≠ 0 := by
    by_contra! hz
    exact r.ne (ContinuousLinearMap.ext hz)
  obtain ⟨v, hv⟩ := h
  refine ⟨(‖r.p v‖ : ℂ)⁻¹ • r.p v, norm_smul_inv_norm hv, ?_⟩
  rw [map_smul, ← mul_apply_eq_comp, r.idem]

def vector : H := r.exists_unit.choose

theorem unit : ‖r.vector‖ = 1 := r.exists_unit.choose_spec.1

theorem fixed : r.p r.vector = r.vector := r.exists_unit.choose_spec.2

def coeff : (H →L[ℂ] H) →ₗ[ℂ] ℂ := expect r.vector

theorem coeff_self : r.coeff r.p = 1 := by
  rw [coeff, expect_apply, r.fixed, inner_self_eq_norm_sq_to_K, r.unit]
  simp

theorem coeff_left (x : H →L[ℂ] H) : r.coeff (r.p * x) = r.coeff x := by
  unfold coeff
  rw [← r.self, expect_star_mul, r.fixed]
  rfl

theorem coeff_right (x : H →L[ℂ] H) : r.coeff (x * r.p) = r.coeff x := by
  rw [coeff, expect_apply, mul_apply_eq_comp, r.fixed]
  rfl

theorem compress (ha : a ∈ A) : r.p * a * r.p = r.coeff a • r.p := by
  obtain ⟨c, he⟩ := r.corner a ha
  have hc := congrArg r.coeff he
  rw [r.coeff_right, r.coeff_left, map_smul, r.coeff_self, smul_eq_mul, mul_one] at hc
  rw [hc, he]

/-- Equality of the two scalar traces of a product of rank-one corners. -/
theorem exchange (ha : a ∈ A) : r.coeff (s.p * a) = s.coeff (a * r.p) := by
  by_cases h : r.p * s.p = 0
  · have e₁ : r.coeff (s.p * a) = 0 := by
      rw [← r.coeff_left, ← mul_assoc, h, zero_mul, map_zero]
    have e₂ : s.coeff (a * r.p) = 0 := by
      rw [← s.coeff_right, mul_assoc, h, mul_zero, map_zero]
    exact e₁.trans e₂.symm
  · apply smul_left_injective ℂ h
    change r.coeff (s.p * a) • (r.p * s.p) = s.coeff (a * r.p) • (r.p * s.p)
    rw [← smul_mul_assoc, ← r.compress (mul_mem s.mem ha), ← mul_smul_comm,
      ← s.compress (mul_mem ha r.mem)]
    simp only [mul_assoc]

def weight (v : H) : ℝ := ‖r.p v‖ ^ 2

theorem expect_eq (v : H) : expect v r.p = (r.weight v : ℂ) := by
  have he := expect_star_mul v r.p r.p
  rw [r.self, r.idem, inner_self_eq_norm_sq_to_K] at he
  simpa [weight] using he

theorem weight_nonneg (v : H) : 0 ≤ r.weight v := sq_nonneg _

theorem weight_zero_iff (v : H) : r.weight v = 0 ↔ r.p v = 0 := by simp [weight]

end Ray
end UniqueCFT.Entropy.PulseWord.Algebra
end
