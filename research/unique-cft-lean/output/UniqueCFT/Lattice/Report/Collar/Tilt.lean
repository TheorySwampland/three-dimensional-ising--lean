module

public import UniqueCFT.Lattice.Report.Collar.Microscopic
public import UniqueCFT.Lattice.Narrow.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative prediction errors after arbitrary common pins. The remote
weight may vanish on any set of complete spin configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

lemma relative_pred (A : Finset Site) (he : 0 ≤ ε) (h : BoxOdds B T ε)
    (t : Pattern T) (σ : SpinConfiguration) :
    |pred ν.val t (A ∪ B) σ - pred ν.val t A σ| ≤ ε * pred ν.val t A σ := by
  let a := readPattern A σ
  let b := readPattern B σ
  have ha := pattern_positive ν a
  have hb : 0 < pair ν.val B A b a := by
    have hp := pattern_positive ν (readPattern (A ∪ B) σ)
    rw [cylinder_union] at hp
    exact hp
  have ht : triple ν.val t a b = triple ν.val b a t := by
    unfold triple
    rw [Set.inter_comm (cylinder t)]
  rw [pred_union]
  change |triple ν.val t a b / pair ν.val B A b a -
    pair ν.val T A t a / ν.val.toMeasure.real (cylinder a)| ≤
      ε * (pair ν.val T A t a / ν.val.toMeasure.real (cylinder a))
  rw [div_sub_div _ _ hb.ne' ha.ne', abs_div, abs_of_pos (mul_pos hb ha),
    div_le_iff₀ (mul_pos hb ha), ht]
  exact (critical_record_gap ν he h b a t).trans_eq (by field_simp)

lemma prediction_sum (T A : Finset Site) (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :
    recordPrediction ν.val T A F σ =
      ∑ t : Pattern T, pred ν.val t A σ * F (extendSpin T t) := by
  rw [recordPrediction, recordMean, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [pred, cond, div_mul_eq_mul_div]

lemma prediction_dominated (T A : Finset Site) (hf : ∀ σ, |F σ| ≤ G σ)
    (σ : SpinConfiguration) :
    |recordPrediction ν.val T A F σ| ≤ recordPrediction ν.val T A G σ := by
  rw [prediction_sum, prediction_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pred_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hf _) (pred_nonneg _ _ _ _)

theorem relative_prediction (A : Finset Site) (he : 0 ≤ ε) (h : BoxOdds B T ε)
    (hf : ∀ σ, |F σ| ≤ G σ) (σ : SpinConfiguration) :
    |recordPrediction ν.val T (A ∪ B) F σ - recordPrediction ν.val T A F σ| ≤
      ε * recordPrediction ν.val T A G σ := by
  rw [prediction_sum, prediction_sum, prediction_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul (relative_pred ν A he h i σ) (hf _) (abs_nonneg _)
    (mul_nonneg he (pred_nonneg _ _ _ _))

/-- Contrast of two hypotheses relative to their common mixture. -/
def contrast (T A : Finset Site) (F G : SpinConfiguration → ℝ) (σ : SpinConfiguration) : ℝ :=
  recordPrediction ν.val T A F σ / recordPrediction ν.val T A G σ

theorem contrast_local (T A : Finset Site) (F G : SpinConfiguration → ℝ) :
    SpinLocal A (contrast ν T A F G) :=
  fun σ τ he => congrArg₂ (· / ·) (recordPrediction_local ν.val T A F σ τ he)
    (recordPrediction_local ν.val T A G σ τ he)

theorem contrast_bound (T A : Finset Site) (hf : ∀ σ, |F σ| ≤ G σ) (σ : SpinConfiguration) :
    |contrast ν T A F G σ| ≤ 1 := by
  have hd := prediction_dominated ν T A hf σ
  unfold contrast
  rw [abs_div]
  rcases (abs_nonneg _ |>.trans hd).eq_or_lt with hz | hp
  · rw [← hz, abs_zero, div_zero]
    exact zero_le_one
  rw [abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact hd

theorem prediction_contrast (T A : Finset Site) (hf : ∀ σ, |F σ| ≤ G σ)
    (σ : SpinConfiguration) :
    recordPrediction ν.val T A G σ * contrast ν T A F G σ =
      recordPrediction ν.val T A F σ := by
  have hd := prediction_dominated ν T A hf σ
  rcases (abs_nonneg _ |>.trans hd).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    exact (abs_nonpos_iff.mp (hd.trans hz.ge)).symm
  exact mul_div_cancel₀ _ hp.ne'

theorem contrast_gap (A : Finset Site) (he : 0 ≤ ε) (h : BoxOdds B T ε)
    (hf : ∀ σ, |F σ| ≤ G σ) (σ : SpinConfiguration) :
    |contrast ν T (A ∪ B) F G σ - contrast ν T A F G σ| ≤ 2 * ε := by
  have hg (τ : SpinConfiguration) : |G τ| ≤ G τ :=
    (abs_of_nonneg ((abs_nonneg _).trans (hf τ))).le
  have hx := relative_prediction ν A he h hf σ
  have hy := relative_prediction ν A he h hg σ
  have hz := contrast_bound ν T (A ∪ B) hf σ
  have hn := prediction_dominated ν T A hf σ
  rcases (abs_nonneg _ |>.trans hn).eq_or_lt with hzero | hp
  · rw [← hzero, mul_zero, sub_zero] at hy
    rw [contrast, contrast, abs_nonpos_iff.mp hy, ← hzero, div_zero, div_zero, sub_self,
      abs_zero]
    exact mul_nonneg (by norm_num) he
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  have haux := (mul_le_of_le_one_right (abs_nonneg _) hz).trans hy
  rw [← abs_mul] at haux
  have hu := (abs_sub _ _).trans (add_le_add hx haux)
  rw [mul_sub, prediction_contrast ν _ _ hf]
  convert hu using 2
  · rw [sub_mul, prediction_contrast ν _ _ hf]
    ring
  ring

end UniqueCFT.Report.Collar
end
