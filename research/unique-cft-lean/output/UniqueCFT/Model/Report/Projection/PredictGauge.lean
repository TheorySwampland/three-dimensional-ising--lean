module

public import UniqueCFT.Model.Report.Projection.Rapid
public import UniqueCFT.Lattice.Report.Null.Gauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A gauge bound for the full predictor. At each layer the
screening cost is paid from the same order of polynomial weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D
open UniqueCFT.Report
open UniqueCFT.Report.Lift (Kernel Local Realized)
open UniqueCFT.Report.Projection

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {K : Kernel P.menu.A} {R : ℝ}
    (hL : Local K R) (h : Realized P μ K)

theorem predict_gauge (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : boundedSeries μ, ∀ b : ℕ → ℝ,
      (∀ j, ∀ᵐ ω ∂μ.toMeasure, |F.val j ω| ≤ b j) →
      Summable (fun j : ℕ => (1+(j:ℝ))^q * b j) →
      Null.gauge q (predict hL h F) ≤ C * ∑' j : ℕ, (1+(j:ℝ))^q * b j := by
  obtain ⟨C,hC,hp⟩ := Null.budget_polynomial q
  refine ⟨C,hC,fun F b hb hs => ?_⟩
  have hn (j : ℕ) : 0 ≤ b j := (hb j).exists.elim fun _ hx => (abs_nonneg _).trans hx
  have hl := F.property.1
  have ht : 0 ≤ ∑' j : ℕ, (1+(j:ℝ))^q * b j :=
    tsum_nonneg fun j => mul_nonneg (by positivity) (hn j)
  refine Null.gauge_le _ _ (mul_nonneg (zero_le_one.trans hC) ht) fun z => ?_
  cases z with
  | point x =>
    rw [Null.Probe.point_apply,Null.Probe.weight,one_pow,one_mul,predict_apply,← Real.norm_eq_abs]
    refine le_trans ?_ (le_mul_of_one_le_left ht hC)
    refine (predict_absolute hL h F x).hasSum.norm_le_of_bounded hs.hasSum fun j => ?_
    rw [Real.norm_eq_abs]
    exact (posterior_bound hL h (inside_extent j) (hl j) (hb j) x).trans
      (le_mul_of_one_le_left (hn j) (one_le_pow₀ (by simp)))
  | variation m x y hxy =>
    rw [Null.Probe.variation_apply,Null.Probe.weight,predict_apply,predict_apply,
      ← Real.norm_eq_abs,← Real.norm_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^q),← norm_mul]
    have he := ((predict_absolute hL h F x).hasSum.sub
      (predict_absolute hL h F y).hasSum).mul_left ((1+(m:ℝ))^q)
    refine he.norm_le_of_bounded (hs.hasSum.mul_left C) fun j => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+(m:ℝ))^q)]
    refine (mul_le_mul_of_nonneg_left
      (posterior_screen hL h (inside_extent j) (hl j) (hb j) hxy) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hp j m) (hn j)).trans_eq (by ring)

end UniqueCFT.Radial
end
