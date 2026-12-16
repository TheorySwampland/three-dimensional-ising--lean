module

public import UniqueCFT.Conformal.Flow
public import Mathlib.Analysis.Calculus.MeanValue

/-! Integration of the separated scalar Ward identity along any special
conformal parameter ray avoiding all poles of the given configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Set
open scoped ContDiff

/-- The weighted kernel is stationary along every admissible path through
a finite separated configuration. Only the denominators at time t enter. -/
theorem WardIdentity.hasDerivAt_weighted {Δ : ℝ} {K : CorrelationKernel}
    (h : WardIdentity Δ K) {n : ℕ} (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) {b : Point 2} {t : ℝ}
    (hp : ∀ i, 0 < specialDenom (t • b) (x i)) :
    HasDerivAt (fun u : ℝ => (∏ i, specialDenom (u • b) (x i) ^ (-Δ)) *
      K n (fun i => specialMap (u • b) (x i))) 0 t := by
  have hweight := hasDerivAt_specialWeight_prod Δ hp
  have hkernel := h.hasDerivAt_kernel hs hx hp
  exact (hweight.mul hkernel).congr_deriv (by ring)

/-- The infinitesimal identity implies finite covariance along all pole-free
segments. No step divides by a correlation, so its zeros are allowed. -/
theorem WardIdentity.special_covariant {Δ : ℝ} {K : CorrelationKernel}
    (h : WardIdentity Δ K) (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) :
    SpecialCovariant Δ K := by
  intro n x hx b hp
  let F := fun u : ℝ => (∏ i, specialDenom (u • b) (x i) ^ (-Δ)) *
    K n (fun i => specialMap (u • b) (x i))
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F 0 t :=
    h.hasDerivAt_weighted (hs n) hx (hp t ht)
  have hconst : F 1 = F 0 := constant_of_has_deriv_right_zero
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)
  have hd (i) : 0 < specialDenom b (x i) := by
    simpa only [one_smul] using hp 1 (right_mem_Icc.mpr zero_le_one) i
  have hprod : 0 < ∏ i, specialDenom b (x i) ^ Δ :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hd i) Δ
  have hzero (y : Point 2) : specialDenom 0 y = 1 := by simp [specialDenom, sqLength]
  have hzero' (y : Point 2) : specialMap 0 y = y := by simp [specialMap, hzero]
  have hinv (i) : specialDenom b (x i) ^ (-Δ) = (specialDenom b (x i) ^ Δ)⁻¹ :=
    Real.rpow_neg (hd i).le Δ
  apply (inv_mul_eq_iff_eq_mul₀ hprod.ne').mp
  simpa only [F, one_smul, zero_smul, hinv, Finset.prod_inv_distrib, hzero, hzero',
    Real.one_rpow, Finset.prod_const_one, one_mul] using hconst

end UniqueCFT
end
