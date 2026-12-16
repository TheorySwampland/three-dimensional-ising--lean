module

public import UniqueCFT.Analysis.Modular.Generation.Test
public import UniqueCFT.Analysis.Modular.Analytic.Triple
import Mathlib.Tactic.Ring

/-! A common shift in a vacuum three-point function gives two matrix
element identities. Imaginary translations yield the modular group and a
half-strip translation yields the modular reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {A B C : ℂ → E →L[ℂ] E}

/-- A real displacement of the parameter preserves all strip bounds
with the width enlarged by its absolute value. -/
theorem AnalyticFamily.translate_real (hA : AnalyticFamily M Ω A)
    (a : ℂ) (ha : a.im = 0) : AnalyticFamily M Ω (fun z => A (z + a)) where
  mem z := hA.mem _
  bound r hr := by
    obtain ⟨K, hK, hb⟩ := hA.bound (r + |a.re|) (add_nonneg hr (abs_nonneg _))
    refine ⟨K, hK, fun z hz => ?_⟩
    have he := hb (z + a) ((abs_add_le _ _).trans (add_le_add_left hz _))
    simpa only [Complex.add_im, ha, add_zero] using he
  vacuum := hA.vacuum.comp (differentiable_id.add (differentiable_const a))
  left r hr := by
    obtain ⟨K, hK, hb⟩ := hA.left (r + |a.re|) (add_nonneg hr (abs_nonneg _))
    exact ⟨K, hK, fun z hz =>
      hb (z + a) ((abs_add_le _ _).trans (add_le_add_left hz _))⟩
  right r hr := by
    obtain ⟨K, hK, hb⟩ := hA.right (r + |a.re|) (add_nonneg hr (abs_nonneg _))
    exact ⟨K, hK, fun z hz =>
      hb (z + a) ((abs_add_le _ _).trans (add_le_add_left hz _))⟩
  kms z X hX := by
    rw [add_right_comm z 1 a]
    exact hA.kms _ _ hX

namespace SmoothFamily

/-- On the imaginary axis the first insertion is self-adjoint. -/
theorem motion_matrix (hA : SmoothFamily h h' A) (hB : SmoothFamily h h' B)
    (hC : SmoothFamily h h' C) (t : ℝ) :
    ⟪motion (standard h h') t (A 0 Ω),
      B (-(t : ℂ) * I / (2 * Real.pi)) (motion (standard h h') t (C 0 Ω))⟫_ℂ =
      ⟪A 0 Ω, B 0 (C 0 Ω)⟫_ℂ := by
  let z := -(t : ℂ) * I / (2 * Real.pi)
  have hz : -conj z = z := by
    simp only [z, map_div₀, map_mul, map_neg, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [hA.orbit, hC.orbit]
  change ⟪A z Ω, B z (C z Ω)⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hA.adj, hz, ← ContinuousLinearMap.adjoint_inner_right (A 0),
    ← ContinuousLinearMap.star_eq_adjoint, hA.selfAdjoint.star_eq]
  exact hA.toAnalyticFamily.triple h' hB.toAnalyticFamily hC.toAnalyticFamily z

/-- The half-strip identity first shifts all three insertions and
then moves the terminal insertion to the front by the KMS relation. -/
theorem midpoint (hA : SmoothFamily h h' A) (hB : SmoothFamily h h' B)
    (hC : SmoothFamily h h' C) :
    ⟪Ω, A (-(1 / 2)) (B 0 (C (1 / 2) Ω))⟫_ℂ =
      ⟪Ω, C 0 (A 0 (B (1 / 2) Ω))⟫_ℂ := by
  have ht := (hA.toAnalyticFamily.translate_real (-(1 / 2)) (by simp)).triple h'
    hB.toAnalyticFamily (hC.toAnalyticFamily.translate_real (1 / 2) (by simp)) (1 / 2)
  have hk := hC.kms 0 _ (mul_mem (hA.mem 0) (hB.mem (1 / 2)))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, zero_add] at hk
  rw [add_neg_cancel, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, zero_add, zero_add] at ht
  exact ht.symm.trans hk.symm

/-- Reflection of the middle operator acts by right multiplication on
a smooth vacuum vector, tested against another smooth vacuum vector. -/
theorem reflection_matrix (hA : SmoothFamily h h' A) (hB : SmoothFamily h h' B)
    (hC : SmoothFamily h h' C) :
    ⟪C 0 Ω, polar (standard h h') (B 0 (polar (standard h h') (A 0 Ω)))⟫_ℂ =
      ⟪C 0 Ω, A 0 (B (1 / 2) Ω)⟫_ℂ := by
  let S := standard h h'
  have he (x y : E) : ⟪x, polar S y⟫_ℂ = ⟪y, polar S x⟫_ℂ := by
    have hu : ⟪polar S (polar S x), polar S y⟫_ℂ = ⟪y, polar S x⟫_ℂ :=
      conjugation_inner S (polar S x) y
    rwa [polar_twice] at hu
  rw [he, hA.reflect, hC.reflect, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hB.selfAdjoint.star_eq,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hA.adj, map_div₀, map_one, map_ofNat,
    ← ContinuousLinearMap.adjoint_inner_right (C 0),
    ← ContinuousLinearMap.star_eq_adjoint, hC.selfAdjoint.star_eq]
  exact hA.midpoint hB hC

end SmoothFamily
end UniqueCFT.Modular
end
