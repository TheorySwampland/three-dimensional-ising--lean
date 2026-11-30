module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.DenseEmbedding

/-!
# Operator bounds for real translation multipliers

The scalar spectral measure of a vector identifies the squared norm of each finite
translation sum with the integral of the squared symbol. When these vector measures
have the prescribed total mass on a dense family, the supremum norm of the symbol
bounds the Hilbert space operator norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction InnerProductSpace

namespace NonzeroQFT

variable {P G X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem complex_inner_self_eq_ofReal_norm_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (w : V) :
    inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K w

/-- Equality of the pairwise Gram kernels gives the norm-square formula for every
finite sum of translations on this vector. -/
theorem translationMultiplier_norm_sq (v : H) (T : G → H →L[ℂ] H)
    (φ : G → X →ᵇ ℂ) (ρ : FiniteMeasure X)
    (hρ : ∀ g h, inner ℂ (T g v) (T h v) = ∫ x, star (φ g x) * φ h x ∂ρ.toMeasure)
    (c : G →₀ ℂ) :
    ‖(c.sum (fun g a => a • T g)) v‖ ^ 2 =
      ∫ x, ‖(c.sum (fun g a => a • φ g)) x‖ ^ 2 ∂ρ.toMeasure := by
  classical
  let f (g : G) : X →ᵇ ℂ := c g • φ g
  have hi (g h : G) : Integrable (fun x => inner ℂ (f g x) (f h x)) ρ.toMeasure := by
    convert! (star (f g) * f h).integrable ρ.toMeasure using 1
    funext x
    rw [RCLike.inner_apply']
    rfl
  have hp (g h : G) : inner ℂ (c g • T g v) (c h • T h v) =
      ∫ x, inner ℂ (f g x) (f h x) ∂ρ.toMeasure := by
    change inner ℂ _ _ = ∫ x, inner ℂ (c g • φ g x) (c h • φ h x) ∂ρ.toMeasure
    simp only [inner_smul_left, inner_smul_right, integral_const_mul, hρ]
    simp only [RCLike.inner_apply', Complex.star_def]
  let S := c.support
  have heq : inner ℂ (∑ g ∈ S, c g • T g v) (∑ h ∈ S, c h • T h v) =
      ∫ x, inner ℂ (∑ g ∈ S, f g x) (∑ h ∈ S, f h x) ∂ρ.toMeasure := by
    simp only [sum_inner, inner_sum]
    rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ fun g _ => hi g h)]
    exact Finset.sum_congr rfl fun h _ => by
      rw [integral_finsetSum _ (fun g _ => hi g h)]
      exact Finset.sum_congr rfl fun g _ => hp g h
  simp only [complex_inner_self_eq_ofReal_norm_sq, integral_complex_ofReal, Complex.ofReal_inj] at heq
  simpa only [Finsupp.sum, sum_apply, smul_apply, S, f] using heq

/-- On a dense family the measures all have mass equal to the squared Hilbert norm.
The resulting translation operator is bounded by the supremum norm of its symbol. -/
theorem translationMultiplier_norm_le (e : P → H) (he : DenseRange e)
    (T : G → H →L[ℂ] H) (φ : G → X →ᵇ ℂ)
    (hρ : ∀ p, ∃ ρ : FiniteMeasure X, ρ.toMeasure.real univ = ‖e p‖ ^ 2 ∧
      ∀ g h, inner ℂ (T g (e p)) (T h (e p)) = ∫ x, star (φ g x) * φ h x ∂ρ.toMeasure)
    (c : G →₀ ℂ) :
    ‖c.sum (fun g a => a • T g)‖ ≤ ‖c.sum (fun g a => a • φ g)‖ := by
  let A := c.sum (fun g a => a • T g)
  let F := c.sum (fun g a => a • φ g)
  apply A.opNorm_le_bound (norm_nonneg F)
  apply isClosed_property (p := fun x => ‖A x‖ ≤ ‖F‖ * ‖x‖) he
    (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm))
  intro p
  obtain ⟨ρ, hmass, hpair⟩ := hρ p
  have hbound : (∫ x, ‖F x‖ ^ 2 ∂ρ.toMeasure) ≤ ∫ _ : X, ‖F‖ ^ 2 ∂ρ.toMeasure := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
    exact ae_of_all _ (fun x => pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm x) 2)
  rw [integral_const, hmass, smul_eq_mul, mul_comm, ← mul_pow] at hbound
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    ((translationMultiplier_norm_sq (e p) T φ ρ hpair c).le.trans hbound)

end NonzeroQFT
