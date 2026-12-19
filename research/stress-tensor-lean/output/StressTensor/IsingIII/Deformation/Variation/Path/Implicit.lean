module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Positivity

/-! Smooth dependence of a small-parameter fixed point on its time and
initial data. The time radius only depends on the Lipschitz constant. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Path

open Filter
open scoped ContDiff Topology NNReal

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem unique_solution {K : ℝ≥0} {A : X → X} (hL : LipschitzWith K A)
    {t : ℝ} (ht : |t| * K < 1) {x y w : X}
    (hy : y = x + t • A y) (hw : w = x + t • A w) : y = w := by
  by_contra hne
  have hdist : dist y w ≤ (|t| * K) * dist y w := by
    calc
      dist y w = dist (x + t • A y) (x + t • A w) := congrArg₂ dist hy hw
      _ = |t| * dist (A y) (A w) := by rw [dist_add_left, dist_smul₀, Real.norm_eq_abs]
      _ ≤ (|t| * K) * dist y w := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL.dist_le_mul y w) (abs_nonneg _)
  exact hdist.not_gt (mul_lt_of_lt_one_left (dist_pos.mpr hne) ht)

variable [CompleteSpace X] [CompleteSpace E] {K : ℝ≥0}

/-- A prescribed solution of the path equation coincides locally with
the smooth implicit branch, by uniqueness of the contractive equation.
In particular no regularity of the prescribed solution is assumed. -/
theorem smooth_solution (A : X → X) (hA : ContDiff ℝ ∞ A) (hL : LipschitzWith K A)
    (T : E →L[ℝ] X) (g : ℝ × E → X)
    (hg : ∀ t : ℝ, |t| < 1 → ∀ x, g (t,x) = T x + t • A (g (t,x))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : ℝ × E, |z.1| < r → ContDiffAt ℝ ∞ g z := by
  let r := 1 / ((K : ℝ) + 1)
  have hr : r ≤ 1 := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)).mpr
      (by rw [one_mul]; exact le_add_of_nonneg_left K.coe_nonneg)
  have small {t : ℝ} (ht : |t| < r) : |t| * K < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).mp ht)
  refine ⟨r, by unfold r; positivity, hr, ?_⟩
  intro z hz
  let H : (ℝ × E) × X → X := fun q => q.2 - (T q.1.2 + q.1.1 • A q.2)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_snd.sub ((T.contDiff.comp contDiff_fst.snd).add
      (contDiff_fst.fst.smul (hA.comp contDiff_snd)))
  have hzero : H (z, g z) = 0 := sub_eq_zero.mpr (hg z.1 (hz.trans_le hr) z.2)
  have hder : (fderiv ℝ H (z, g z)).comp (.inr ℝ (ℝ × E) X) =
      ContinuousLinearMap.id ℝ X - z.1 • fderiv ℝ A (g z) := by
    have h := (hH.differentiable (by simp) (z, g z)).hasFDerivAt.comp (g z)
      (hasFDerivAt_prodMk_right z (g z))
    exact h.unique ((hasFDerivAt_id (g z)).sub
      (((hA.differentiable (by simp) (g z)).hasFDerivAt.const_smul z.1).const_add (T z.2)))
  have hinv : ((fderiv ℝ H (z, g z)).comp (.inr ℝ (ℝ × E) X)).IsInvertible := by
    rw [hder]
    have hn : ‖z.1 • fderiv ℝ A (g z)‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hL)
        (abs_nonneg z.1)).trans_lt (small hz)
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ X (Units.oneSub _ hn), rfl⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ∞ H (z, g z) := hH.contDiffAt
  refine (hc.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_apply_implicitFunction hn hinv,
    (continuous_fst.abs.tendsto z).eventually_lt_const hz] with u hu ht
  rw [hzero] at hu
  exact unique_solution hL (small ht) (hg u.1 (ht.trans_le hr) u.2) (sub_eq_zero.mp hu)

end StressTensor.IsingIII.Deformation.Variation.Path
