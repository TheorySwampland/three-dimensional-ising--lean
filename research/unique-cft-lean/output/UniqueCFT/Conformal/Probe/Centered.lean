module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! Centered lattice differences of the *smooth probe*, used to test
a family of spatial kernels that need not themselves be differentiable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Metric Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : X → ℝ} {h ε : ℝ}

/-- The direction is unscaled. In the even lattice application the
scalar step is twice the original lattice mesh. -/
def centered (h : ℝ) (a : X) (f : X → ℝ) (x : X) : ℝ :=
  (f (x + h • a) - f (x - h • a)) / (2 * h)

theorem centered_eq_derivative (hK : Differentiable ℝ K) (hh : 0 < h) (a x : X) :
    ∃ t : ℝ, |t| < h ∧ centered h a K x = fderiv ℝ K (x + t • a) a := by
  let y (t : ℝ) := x + t • a
  have hy (t : ℝ) : HasDerivAt y a t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const a).const_add x
  have hd (t : ℝ) : HasDerivAt (K ∘ y) (fderiv ℝ K (y t) a) t :=
    (hK (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (K ∘ y)
    (fun t => fderiv ℝ K (y t) a) (neg_lt_self hh)
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  refine ⟨t, abs_lt.mpr ht, ?_⟩
  simpa only [centered, Function.comp_apply, y, neg_smul, ← sub_eq_add_neg,
    sub_neg_eq_add, two_mul] using he.symm

/-- The error is uniform in the basepoint and in all unit directions.
In particular, it is independent of the microscopic spin configuration. -/
theorem centered_uniform (hK : ContDiff ℝ 1 K) (hc : HasCompactSupport K)
    (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d → ∀ a x : X, ‖a‖ ≤ 1 →
      |fderiv ℝ K x a - centered h a K x| ≤ ε := by
  have hu := (hc.fderiv ℝ).uniformContinuous_of_continuous
    (hK.continuous_fderiv one_ne_zero)
  obtain ⟨d, hd, hb⟩ := Metric.uniformContinuous_iff.mp hu ε he
  refine ⟨d, hd, fun h hh hhd a x ha => ?_⟩
  obtain ⟨t, ht, ht'⟩ := centered_eq_derivative (hK.differentiable one_ne_zero) hh a x
  have hdist : dist x (x + t • a) < d := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ha) (ht.trans_le hhd)
  rw [ht', ← Real.norm_eq_abs, ← sub_apply]
  refine ((fderiv ℝ K x - fderiv ℝ K (x + t • a)).le_opNorm a).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ha).trans ?_
  simpa only [dist_eq_norm] using (hb hdist).le

end UniqueCFT.Probe
end
