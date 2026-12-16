module

public import UniqueCFT.Analysis.Modular.Frequency
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Bounded unitary approximations to the modular group. Their orbits on
an earlier spectral window coincide exactly for every real time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex NormedSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- Evolution under the generator clamped at the indicated frequency. -/
def approx (n : ℕ) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (t • (I • generator S n))

theorem approx_unitary (n : ℕ) (t : ℝ) : approx S n t ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  have h := (generator_selfAdjoint S n).smul_mem_skewAdjoint Complex.conj_I
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp h, smul_neg]

theorem approx_norm (n : ℕ) (t : ℝ) (x : E) : ‖approx S n t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (approx_unitary S n t) x

theorem approx_isometry (n : ℕ) (t : ℝ) : Isometry (approx S n t) :=
  AddMonoidHomClass.isometry_of_norm _ (approx_norm S n t)

theorem approx_zero (n : ℕ) : approx S n 0 = 1 := by
  rw [approx, zero_smul, NormedSpace.exp_zero]

theorem approx_add (n : ℕ) (s t : ℝ) : approx S n (s + t) = approx S n s * approx S n t := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold approx
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

theorem approx_continuous (n : ℕ) (x : E) : Continuous (fun t => approx S n t x) := by
  have hc : Continuous (approx S n) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const _ t).continuousAt
  exact hc.clm_apply continuous_const

theorem approx_derivative (n : ℕ) (x : E) :
    HasDerivAt (fun t => approx S n t x) (I • generator S n x) 0 := by
  have he := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_exp_smul_const (I • generator S n) (0 : ℝ))
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using! he

theorem approx_commute (m n : ℕ) (t : ℝ) : Commute (approx S m t) (low S n) :=
  (((generator_commute S m n).smul_left I).smul_left t).exp_left

/-- The exponential identity follows by intertwining the bounded
generators, and therefore holds for all real times simultaneously. -/
theorem approx_low {m n : ℕ} (hm : n ≤ m) (t : ℝ) (x : E) :
    approx S m t (low S n x) = approx S n t (low S n x) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have he : SemiconjBy (low S n) (generator S m) (generator S n) :=
    (generator_commute S m n).symm.eq.trans (generator_low S hm)
  have ht : SemiconjBy (low S n) (approx S m t) (approx S n t) :=
    ((he.smul_right I).smul_right t).exp_right
  exact DFunLike.congr_fun ((approx_commute S m n t).eq.trans ht) x

end UniqueCFT.Modular
end
