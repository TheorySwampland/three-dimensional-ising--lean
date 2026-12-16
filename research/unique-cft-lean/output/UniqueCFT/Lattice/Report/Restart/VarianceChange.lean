module

public import UniqueCFT.Lattice.Report.Restart.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lipschitz control of the private variance at the two reference
gains. The coefficient goes to zero uniformly in the fine width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

private theorem coordinate_variance {r s a b w M C D : ℝ}
    (hr : |r| ≤ C) (hs : |s| ≤ C) (hd : |r-s| ≤ C*D)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hw : |w| ≤ M) :
    |r^2*w^2*(1-a^2) - s^2*w^2*(1-b^2)| ≤ 2*C^2*M^2*(D+|a-b|) := by
  have hC := (abs_nonneg _).trans hr
  have ht : |1-a^2| ≤ 1 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,one_pow] at he
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact sub_le_self _ (sq_nonneg _)
  have h₁ : |r^2-s^2| ≤ C*D*(C+C) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hr hs)) (abs_nonneg _)
      ((abs_nonneg _).trans hd)
  have h₂ : |b^2-a^2| ≤ 2*|a-b| := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm b a]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      ((add_le_add hb ha).trans_eq (by norm_num))) (abs_nonneg _)
  have h₃ : |w^2| ≤ M^2 := by
    rw [abs_of_nonneg (sq_nonneg _),sq_le_sq]
    exact hw.trans (le_abs_self _)
  have h₄ : |s^2| ≤ C^2 := by
    rw [abs_of_nonneg (sq_nonneg _),sq_le_sq]
    exact hs.trans (le_abs_self _)
  rw [show r^2*w^2*(1-a^2) - s^2*w^2*(1-b^2) =
      (r^2-s^2)*w^2*(1-a^2) + s^2*w^2*(b^2-a^2) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  have hx := mul_le_mul h₁ h₃ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hy := mul_le_mul h₄ h₃ (abs_nonneg _) (sq_nonneg _)
  exact (add_le_add (mul_le_mul hx ht (abs_nonneg _)
    ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hx))
    (mul_le_mul hy h₂ (abs_nonneg _) (by positivity))).trans_eq (by ring)

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D B : ℝ} {W V : Allowed P s}

theorem variance_integrable (W : Allowed P s) (n : ℕ) (f : RealTest) :
    Integrable (variance W n f) ν.val.toMeasure := by
  have he : variance W n f = fun σ => power W n f σ - (signal W n f σ)^2 := by
    funext σ
    rw [power_eq,add_sub_cancel_left]
  rw [he]
  exact ((power_local W n f).integrable ν.val).sub ((signal_local W n f).square.integrable ν.val)

theorem FactorControl.variance_gap (c : FactorControl P n B)
    (h : Close W V D) (hd : 0 < D) (f : RealTest) (σ : SpinConfiguration) :
    |variance W n f σ - variance V n f σ| ≤
      2*(B/(n:ℝ)^2)^2*(supBound f)^2*((n:ℝ)^3*D + ∑ i, |gap W V n σ i|) := by
  rw [variance,variance,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hc (i : Index n) := coordinate_variance (c.bound W) (c.bound V) (c.change h hd)
    ((laws W n σ i).abs_mean_bound W.reportAt.score)
    ((laws V n σ i).abs_mean_bound V.reportAt.score) (weight_le n f i.val)
  apply (Finset.sum_le_sum (fun i _ => hc i)).trans_eq
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    card_index]
  rfl

theorem FactorControl.variance_integral (c : FactorControl P n B)
    (h : Close W V D) (hd : 0 < D) (f : RealTest) :
    (∫ σ, |variance W n f σ - variance V n f σ| ∂ν.val.toMeasure) ≤
      4*B^2*(supBound f)^2/(n:ℝ) * D := by
  have h₁ := ((variance_integrable W n f).sub (variance_integrable V n f)).abs
  have h₂ : Integrable (fun σ => ∑ i, |gap W V n σ i|) ν.val.toMeasure :=
    integrable_finsetSum _ (fun i _ => (gap_local W V n i).abs.integrable ν.val)
  have h₃ : Integrable (fun _ => (n:ℝ)^3*D) ν.val.toMeasure := integrable_const _
  apply (integral_mono h₁ ((h₃.add h₂).const_mul _) (c.variance_gap h hd f)).trans
  rw [integral_const_mul,integral_add' h₃ h₂,integral_const,probReal_univ,one_smul]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.total_abs hd n))
    (by positivity : 0 ≤ 2*(B/(n:ℝ)^2)^2*(supBound f)^2)).trans_eq
  have := c.width
  field_simp
  ring

end UniqueCFT.Report.Restart
end
