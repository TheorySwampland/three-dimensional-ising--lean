module

public import UniqueCFT.Analysis.FirstOrderSum
public import UniqueCFT.Lattice.Report.Speed.Partition
import Mathlib.Tactic.Ring

/-! Bounds on a log partition and its derivative in terms of bounds
on the individual exponents. All error estimates are polynomial in
the common size, even for arbitrarily rare records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Speed

open Real
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : A → E → ℝ} {K : Set E} {B : ℝ}

def free (f : A → E → ℝ) (x : E) := log (partition (fun i => f i x))

theorem free_deriv (hf : ∀ i x, DifferentiableAt ℝ (f i) x) (x h : E) :
    fderiv ℝ (free f) x h =
      (gibbs (fun i => f i x)).mean (fun i => fderiv ℝ (f i) x h) := by
  have hd : HasFDerivAt (free f)
      (∑ i, (gibbs (fun j => f j x)).mass i • fderiv ℝ (f i) x) x :=
    log_partition_derivative (f := f) (fun i => (hf i x).hasFDerivAt)
  rw [hd.fderiv]
  simp only [sum_apply,smul_apply,smul_eq_mul,Law.mean]

theorem free_bound (hc : Convex ℝ K) (hf : ∀ i x, DifferentiableAt ℝ (f i) x)
    (hB : 0 ≤ B) (h : ∀ i, FirstOrder (f i) K B) :
    FirstOrder (free f) K (B+4*B^2) := by
  have hh (i : A) (x : E) (hx : x ∈ K) (z : E) :
      |fderiv ℝ (f i) x z| ≤ B * ‖z‖ :=
    ((fderiv ℝ (f i) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((h i).bound _ hx) (norm_nonneg _))
  refine FirstOrder.of_variation hc (by positivity) (fun x =>
    (log_partition_derivative (f := f) (fun i => (hf i x).hasFDerivAt)).differentiableAt) ?_ ?_
  · intro x hx
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * B^2))
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro z
    rw [free_deriv hf, Real.norm_eq_abs]
    exact Law.abs_mean_bound _ (fun i => hh i x hx z)
  intro x hx y hy
  rw [dist_eq_norm (fderiv ℝ (free f) _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) dist_nonneg) ?_
  intro z
  rw [sub_apply,free_deriv hf,free_deriv hf,Real.norm_eq_abs]
  let p := gibbs (fun i => f i y)
  let q := gibbs (fun i => f i x)
  let F := fun i => fderiv ℝ (f i) y z
  let G := fun i => fderiv ℝ (f i) x z
  have h₁ : |p.mean F - p.mean G| ≤ B * dist y x * ‖z‖ := by
    rw [← Law.mean_sub]
    apply Law.abs_mean_bound
    intro i
    have hl := (h i).variation x hx y hy
    rw [dist_eq_norm (fderiv ℝ (f i) _)] at hl
    exact ((fderiv ℝ (f i) y - fderiv ℝ (f i) x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have h₂ : |p.mean G - q.mean G| ≤ 4*(B*dist y x)*(B*‖z‖) := by
    rw [← Real.dist_eq]
    exact gibbs_mean_dist (fun i => f i y) (fun i => f i x) (fun i => (h i).change x hx y hy)
      (f := G) (fun i => hh i x hx z)
  exact ((abs_sub_le (p.mean F) (p.mean G) (q.mean G)).trans
    (add_le_add h₁ h₂)).trans_eq (by ring)

end UniqueCFT.Report.Speed
end
