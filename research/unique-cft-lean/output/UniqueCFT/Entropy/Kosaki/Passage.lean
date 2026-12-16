module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! One-sided passage to a real integral on the positive axis. Applying
dominated convergence to the positive excess needs an envelope on just
one side. In the lower bound it suffices that all tests are nonnegative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {g d : ℝ → ℝ} {ε : ℝ}

/-- An upper estimate can be passed pointwise through the integral with
only an upper envelope, without convergence of the functions themselves. -/
theorem eventually_integral_le (hF : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hd : IntegrableOn d (Ioi 0))
    (hbound : ∀ n t, 0 < t → F n t ≤ d t)
    (h : ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, F n t < g t + η)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ t in Ioi (0 : ℝ), F n t) ≤ (∫ t in Ioi (0 : ℝ), g t) + ε := by
  let r (n : ℕ) (t : ℝ) := max (F n t - g t) 0
  let b (t : ℝ) := max (d t - g t) 0
  have hr (n : ℕ) : IntegrableOn (r n) (Ioi 0) :=
    (Integrable.sub (hF n) hg).sup (integrable_zero _ _ _)
  have hb : IntegrableOn b (Ioi 0) :=
    (Integrable.sub hd hg).sup (integrable_zero _ _ _)
  have ht : Tendsto (fun n => ∫ t in Ioi (0 : ℝ), r n t) atTop (𝓝 0) := by
    have hx := tendsto_integral_of_dominated_convergence
      (F := r) (f := fun _ => (0 : ℝ)) b (fun n => (hr n).aestronglyMeasurable) hb
    simp only [integral_zero] at hx
    apply hx
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub (hbound n t ht) le_rfl) le_rfl
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine Metric.tendsto_nhds.mpr fun η hη => ?_
      filter_upwards [h t ht η hη] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) hη
  filter_upwards [ht.eventually_lt_const hε] with n hn
  have hle := setIntegral_mono_on (hF n) (hg.add (hr n)) measurableSet_Ioi fun t _ => by
    change F n t ≤ g t + max (F n t - g t) 0
    linarith only [le_max_left (F n t - g t) 0]
  simp only [Pi.add_apply, integral_add hg (hr n)] at hle
  exact hle.trans (add_le_add le_rfl hn.le)

/-- Reverse Fatou for a pointwise real upper limit. -/
theorem eventually_integral_le_of_limsup (hF : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hd : IntegrableOn d (Ioi 0))
    (hbound : ∀ n t, 0 < t → F n t ≤ d t)
    (h : ∀ t : ℝ, 0 < t → limsup (fun n => F n t) atTop ≤ g t)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ t in Ioi (0 : ℝ), F n t) ≤ (∫ t in Ioi (0 : ℝ), g t) + ε := by
  refine eventually_integral_le hF hg hd hbound (fun t ht η hη => ?_) hε
  exact eventually_lt_of_limsup_lt ((h t ht).trans_lt (lt_add_of_pos_right _ hη))
    (isBoundedUnder_of_eventually_le (.of_forall fun n => hbound n t ht))

/-- The lower comparison requires no upper envelope. -/
theorem eventually_integral_ge_of_liminf (hF : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (hn : ∀ n t, 0 < t → 0 ≤ F n t)
    (h : ∀ t : ℝ, 0 < t → g t ≤ liminf (fun n => F n t) atTop)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ t in Ioi (0 : ℝ), g t) - ε ≤ (∫ t in Ioi (0 : ℝ), F n t) := by
  have h' (t : ℝ) (ht : 0 < t) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, -F n t < -g t + η := by
    have he := eventually_lt_of_lt_liminf ((sub_lt_self _ hη).trans_le (h t ht))
      (isBoundedUnder_of_eventually_ge (.of_forall fun n => hn n t ht))
    filter_upwards [he] with n he
    linarith
  have hu := eventually_integral_le (F := fun n t => -F n t) (g := fun t => -g t)
    (d := fun _ => 0) (fun n => (hF n).neg) hg.neg integrableOn_zero
    (fun n t ht => neg_nonpos.mpr (hn n t ht)) h' hε
  filter_upwards [hu] with n hh
  rw [integral_neg, integral_neg] at hh
  linarith

end UniqueCFT.Entropy.Kosaki
end
