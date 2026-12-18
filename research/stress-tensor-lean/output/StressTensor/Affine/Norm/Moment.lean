module

public import StressTensor.Affine.Norm.Basic
public import UniqueCFT.Observation.MixtureMoment
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! Differentiating the tensor coefficients of a finite signal law.
All estimates in this file are allowed to depend on the finite model.
They serve only to justify exchanging a derivative with the Gaussian
series at a fixed mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter UniqueCFT.Observation.Mixture
open scoped Topology

variable {Ω I : Type*} [Fintype Ω]
  (p : Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I)

/-- A coordinate of the ordinary spin moment in orthonormal units. -/
def tensor (n : ℕ) (t : Fin n → I) : ℝ :=
  ∑ ω, p ω * ∏ j, S ω (t j)

theorem tensor_amplified [Fintype I] (c : ℝ) (n : ℕ) (t : Fin n → I) :
    moment p (fun i => c • S i) (EuclideanSpace.basisFun I ℝ) n t =
      c ^ n * tensor p S n t := by
  classical
  simp only [moment, powerCoord, tensor, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul, RCLike.conj_to_real,
    one_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem hasDerivAt_tensor (n : ℕ) (t : Fin n → I) (r : ℝ) :
    HasDerivAt (fun a : ℝ => tensor p (S + a • V) n t)
      (tangentMoment p (S + r • V) V n t) r := by
  unfold tensor tangentMoment
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (p i) ?_
  have hd (j : Fin n) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun a : ℝ => (S + a • V) i (t j)) (V i (t j)) r := by
    simpa using (((hasDerivAt_id' r).mul_const (V i (t j))).const_add (S i (t j)))
  simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hd

/-- A geometric majorant valid also when the same coordinate is used
in several slots of a tensor. -/
theorem tangentMoment_le (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {R : ℝ} (hR : 0 ≤ R) (hS : ∀ i j, |S i j| ≤ R) (hV : ∀ i j, |V i j| ≤ R)
    (n : ℕ) (t : Fin n → I) : |tangentMoment p S V n t| ≤ (2*R)^n := by
  have hb (i : Ω) (j : Fin n) :
      |V i (t j) * ∏ k ∈ Finset.univ.erase j, S i (t k)| ≤ R ^ n := by
    rw [abs_mul, Finset.abs_prod]
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
      (fun k _ => abs_nonneg (S i (t k))) (fun k _ => hS i (t k))
    refine (mul_le_mul (hV i _) hprod (Finset.prod_nonneg fun _ _ => abs_nonneg _) hR).trans_eq ?_
    rw [mul_comm, Finset.prod_erase_mul _ (fun _ => R) (Finset.mem_univ j),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i, p i * ∑ _ : Fin n, R ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun j _ => hb i j)) (hp i)
    _ ≤ _ := by
      rw [← Finset.sum_mul, h1, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast n.lt_two_pow_self.le) (pow_nonneg hR _)

theorem tensor_slope_tendsto (n : ℕ) (t : Fin n → I) :
    Tendsto (fun a : ℝ => (tensor p (S + a • V) n t - tensor p S n t) / a)
      (𝓝[≠] 0) (𝓝 (tangentMoment p S V n t)) := by
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using
    (hasDerivAt_tensor p S V n t 0).tendsto_slope_zero

theorem tensor_slope_bound [Fintype I] (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, |a| ≤ 1 → ∀ n : ℕ, ∀ t : Fin n → I,
      |(tensor p (S + a • V) n t - tensor p S n t) / a| ≤ R ^ n := by
  let R := ∑ i, ∑ j, (|S i j| + |V i j|)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hb (i : Ω) (j : I) : |S i j| + |V i j| ≤ R :=
    (Finset.single_le_sum (f := fun j => |S i j| + |V i j|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (|S i j| + |V i j|))
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
  refine ⟨2 * R, by positivity, fun a ha n t => ?_⟩
  have hu (r : ℝ) (hr : r ∈ Metric.closedBall (0 : ℝ) 1) :
      ‖deriv (fun u : ℝ => tensor p (S + u • V) n t) r‖ ≤ (2 * R)^n := by
    rw [(hasDerivAt_tensor p S V n t r).deriv, Real.norm_eq_abs]
    apply tangentMoment_le p _ _ hp h1 hR
    · intro i j
      have hr' : |r| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (abs_add_le _ _).trans ((add_le_add le_rfl
        ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) hr'))).trans (hb i j))
    · exact fun i j => (le_add_of_nonneg_left (abs_nonneg _)).trans (hb i j)
  have hm := (convex_closedBall (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hasDerivAt_tensor p S V n t r).differentiableAt) hu
    (Metric.mem_closedBall_self zero_le_one)
    (show a ∈ Metric.closedBall (0 : ℝ) 1 by simpa [Metric.mem_closedBall, Real.dist_eq] using ha)
  by_cases ha' : a = 0
  · rw [ha', div_zero, abs_zero]
    positivity
  rw [abs_div, div_le_iff₀ (abs_pos.mpr ha')]
  simpa only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] using hm

end StressTensor.Affine.Norm
end
