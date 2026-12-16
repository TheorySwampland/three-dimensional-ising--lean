module

public import UniqueCFT.Entropy.Transfer.Likelihood
import Mathlib.Tactic.Linarith

/-!
# From a fixed finite report to vanishing correlations

The report law can be continuous. For each report value it suffices to
approximate one signed column by functions of finite magnetic labels.
No common finite partition over all report values is needed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter MeasureTheory
open scoped Topology

variable {A H P : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (H n)]
    {p : ∀ n, A n → ℝ} {J : ∀ n, A n → H n → ℝ} {π : ∀ m n, A n → P m}

def Refines (π : ∀ m n, A n → P m) : Prop :=
  ∀ m k, m ≤ k → ∀ n, ∃ u : P k → P m, ∀ a, u (π k n a) = π m n a

/-- Approximation in the unnormalized column of a report. This is an
L¹ estimate for its conditional density relative to the observed block. -/
def Predicted (p : ∀ n, A n → ℝ) (π : ∀ m n, A n → P m)
    (L : ∀ n, A n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ n in atTop, ∃ u : P m → ℝ,
    ∑ a, |L n a - p n a * u (π m n a)| ≤ ε

theorem Predicted.pairing {L : ∀ n, A n → ℝ}
    (h : Predicted p π L) (hr : Refines π) {k r : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (ht : Tendsto r atTop atTop)
    {f : ∀ n, A (r n) → ℝ} (hf : ∀ n, Invisible p π (r n) (k n) (f n)) :
    Tendsto (fun n => ∑ a, L (r n) a * f n a) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := h _ (half_pos hε)
  filter_upwards [hk.eventually (eventually_ge_atTop m), ht.eventually hm] with n hn hu
  obtain ⟨u, h₁⟩ := hu
  obtain ⟨v, hv⟩ := hr m (k n) hn (r n)
  have hz := (hf n).2 (u ∘ v)
  simp only [Function.comp_apply, hv] at hz
  rw [Real.dist_eq, sub_zero, ← sub_zero (∑ _, _), ← hz, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans h₁)) (half_lt_self hε)
  intro a _
  rw [mul_right_comm (p _ _), ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((hf n).1 a)

/-- Densities against a fixed reference measure, indexed by the microscopic
configurations of one endpoint. -/
structure Report (A : ℕ → Type*) [∀ n, Fintype (A n)] where
  Y : Type
  [measurableSpace : MeasurableSpace Y]
  μ : Measure Y
  joint : ∀ n, A n → Y → ℝ
  positive : ∀ n a y, 0 ≤ joint n a y
  measurable : ∀ n a, Measurable (joint n a)
  limit : Y → ℝ
  law : LikelihoodLimit μ (fun n y => ∑ a, joint n a y) limit

attribute [instance] Report.measurableSpace

namespace Report

variable (R : Report A)

def signed (n : ℕ) (f : A n → ℝ) (y : R.Y) : ℝ := ∑ a, R.joint n a y * f a

def Local (p : ∀ n, A n → ℝ) (π : ∀ m n, A n → P m) : Prop :=
  ∀ᵐ y ∂R.μ, Predicted p π (fun n a => R.joint n a y)

/-- The report contribution bounds every separated pairing up to a small
conditional covariance and any subsequent observation truncation error. -/
def Bounds (J : ∀ n, A n → H n → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ f : A n → ℝ, ∀ g : H n → ℝ,
    (∀ a, |f a| ≤ 1) → (∀ h, |g h| ≤ 1) →
    |∑ a, ∑ h, J n a h * f a * g h| ≤ ε + ∫ y, |R.signed n f y| ∂R.μ

variable {R}

theorem Local.integral_zero (h : R.Local p π) (hr : Refines π) {k r : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (ht : Tendsto r atTop atTop)
    {f : ∀ n, A (r n) → ℝ} (hf : ∀ n, Invisible p π (r n) (k n) (f n)) :
    Tendsto (fun n => ∫ y, |R.signed (r n) (f n) y| ∂R.μ) atTop (𝓝 0) := by
  apply (R.law.comp ht).abs_integral_zero
  · intro n
    exact (Finset.measurable_fun_sum _ fun a _ =>
      (R.measurable _ a).mul measurable_const).aestronglyMeasurable
  · intro n y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (R.positive _ _ _)]
    exact mul_le_of_le_one_right (R.positive _ _ _) ((hf n).1 a)
  · exact h.mono fun _ hy => hy.pairing hr hk ht hf

end Report

theorem decorrelation_of_reports (hr : Refines π)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : Report A, R.Local p π ∧ R.Bounds J ε) :
    Decorrelation p J π := by
  intro r m hr' hm f g hf hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hl, hb⟩ := h _ (half_pos hε)
  have hz := hl.integral_zero hr hm hr' hf
  filter_upwards [hr'.eventually hb, hz.eventually_lt_const (half_pos hε)] with n hn hn'
  rw [Real.dist_eq, sub_zero]
  exact (hn (f n) (g n) (hf n).1 (hg n)).trans_lt (by linarith)

end UniqueCFT.Entropy.Transfer
end
