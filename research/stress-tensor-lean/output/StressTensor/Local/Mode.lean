module

public import StressTensor.Local.Adjoint
public import StressTensor.Local.Fourier.Stein
public import StressTensor.Local.Weak
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

/-! Passing a real Fourier mode from a larger noise space to the
active sensors costs one scalar Gaussian factor. The modulus of
continuity of a mode is controlled by two second moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {Ω E F : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def mode (μ : Measure E) (f : E → ℝ) (a : ℝ) (v : E) :=
  ∫ y, f y * Real.cos (a + ⟪y,v⟫) ∂μ

theorem mode_projected (W : E →ₗᵢ[ℝ] F) (p : Ω → ℝ) (S V : Ω → E)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (v : F) (a : ℝ) :
    (∫ y, (score p S V (readProjection W y) * density p S (readProjection W y)) *
      Real.cos (⟪y,v⟫ + a) ∂stdGaussian F) =
    Real.exp ((‖readProjection W v‖^2 - ‖v‖^2) / 2) *
      mode (reportLaw p S) (score p S V) a (readProjection W v) := by
  have he := Fourier.score_phase p (W ∘ S) (W ∘ V) hp h1 v a
  rw [reportLaw, (isDensity p (W ∘ S) hp h1).integral_densityMeasure] at he
  unfold expectation at he
  have ht :
      (∫ y, (score p S V (readProjection W y) * density p S (readProjection W y)) *
        Real.cos (⟪y,v⟫ + a) ∂stdGaussian F) =
      ∫ y, density p (W ∘ S) y * (score p (W ∘ S) (W ∘ V) y *
        Real.cos (a + ⟪y,v⟫)) ∂stdGaussian F := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only; rw [Mixture.density_readProjection, score_projected, add_comm]
    ring
  rw [ht, he, mode, Fourier.score_phase p S V hp h1]
  simp only [readProjection_inner_left, Function.comp_apply, ← mul_assoc, mul_neg,
    ← Real.exp_add]
  congr 3
  ring

theorem cos_mem (μ : Measure E) [IsFiniteMeasure μ] (a : ℝ) (v : E) :
    MemLp (fun y => Real.cos (a + ⟪y,v⟫)) 2 μ := by
  apply MemLp.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

theorem inner_l2 (v : E) :
    L2Bound (stdGaussian E) (fun y => ⟪v,y⟫) ‖v‖ := by
  apply L2Bound.of_integral_le
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_inner_sq v)) (norm_nonneg _)
  exact (integral_inner_sq v).le

variable {p f : E → ℝ} {A B : ℝ}

theorem cos_delta (hd : IsDensity (stdGaussian E) p)
    (hp : L2Bound (stdGaussian E) p B) (a : ℝ) (v w : E) :
    L2Bound (densityMeasure (stdGaussian E) p)
      (fun y => Real.cos (a + ⟪y,v⟫) - Real.cos (a + ⟪y,w⟫))
      (Real.sqrt (B * (2 * dist v w))) := by
  have := hd.isProbabilityMeasure
  let g (y : E) := Real.cos (a + ⟪y,v⟫) - Real.cos (a + ⟪y,w⟫)
  have h (y : E) : g y ^ 2 ≤ 2 * |⟪v-w,y⟫| := by
    have hu : |g y| ≤ 2 := (abs_sub _ _).trans ((add_le_add (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by norm_num))
    have hv : |g y| ≤ |⟪v-w,y⟫| := by
      have he := Real.abs_cos_sub_cos_le (a + ⟪y,v⟫) (a + ⟪y,w⟫)
      rwa [add_sub_add_left_eq_sub, ← inner_sub_right, real_inner_comm (v-w) y] at he
    rw [← sq_abs, sq]
    exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  have hg : L2Bound (stdGaussian E) (fun y => g y ^ 2) (2 * dist v w) := by
    rw [dist_eq_norm]
    exact l2_dominate (inner_l2 (v-w)) (by unfold g; fun_prop)
      (by norm_num) (fun y => by rw [abs_of_nonneg (sq_nonneg _)]; exact h y)
  apply L2Bound.of_integral_le ((cos_mem _ a v).sub (cos_mem _ a w)) (Real.sqrt_nonneg _)
  rw [hd.integral_densityMeasure, Real.sq_sqrt (mul_nonneg hp.nonneg hg.nonneg)]
  exact (le_abs_self _).trans (pair_l2 hp hg)

theorem mode_dist (hd : IsDensity (stdGaussian E) p) (hp : L2Bound (stdGaussian E) p B)
    (hf : L2Bound (densityMeasure (stdGaussian E) p) f A) (a : ℝ) (v w : E) :
    dist (mode (densityMeasure (stdGaussian E) p) f a v)
      (mode (densityMeasure (stdGaussian E) p) f a w) ≤ A * Real.sqrt (B * (2 * dist v w)) := by
  have := hd.isProbabilityMeasure
  have hi (x) : Integrable (fun y => f y * Real.cos (a + ⟪y,x⟫))
      (densityMeasure (stdGaussian E) p) := hf.memLp.integrable_mul (cos_mem _ _ _)
  rw [Real.dist_eq, mode, mode, ← integral_sub (hi v) (hi w)]
  simp only [← mul_sub]
  exact pair_l2 hf (cos_delta hd hp a v w)

end StressTensor.Local
end
