module

public import UniqueCFT.Entropy.Inner.Far.Polar
public import UniqueCFT.Entropy.Inner.Far.Budget
import Mathlib.Tactic.Linarith

/-! Signed angular variation on an entire annulus, controlled by a
single finite arm at the terminal radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Metric Real

variable {S : Finset Site → ℝ} {M m t s : ℝ}

theorem arcEntry_integrable (h : StripEntropy S M) (hs : 0 < s) (ht : s ≤ t)
    (m ξ w l : ℝ) :
    IntegrableOn (fun r => r * arcEntry S m ξ w l r) (Ico s t) := by
  let f := fun z : ℂ => fourPrice S (back m ξ ‖z‖) (outgoing m ξ w l ‖z‖) z
  let g := fun p : ℝ × ℝ => p.1 * f (capPoint p.1 0 p.2)
  have hP := Moving.compose (window_back m ξ) (back_graph m ξ) measurable_norm
  have hR := Moving.compose (window_outgoing m ξ w l) (outgoing_graph m ξ w l) measurable_norm
  have hg : Measurable g := measurable_fst.mul
    ((hP.four_measurable hR S).comp (measurable_capPoint measurable_fst measurable_const measurable_snd))
  have hi : Integrable g ((volume.restrict (Ico s t)).prod (volume.restrict (Ioo (-π) π))) := by
    refine Integrable.of_bound hg.aestronglyMeasurable (t*(4*M)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)]
      with p hp
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hs.trans_le hp.1)]
    exact mul_le_mul hp.2.le (four_bound h.site _ _ _) (abs_nonneg _) (hs.le.trans ht)
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  simp only [arcEntry,g,f,capPoint_norm (hs.trans_le hr.1), integral_const_mul]

theorem wing (h : StripEntropy S M) (hs : 0 < s) (ht : s ≤ t)
    (hm : 0 ≤ m) (ξ w l : ℝ) :
    IntegrableOn (fun r => r * arcEntry S m ξ w l r) (Icc s t) ∧
      (∫ r in Icc s t, r * arcEntry S m ξ w l r) ≤ excess S t (m*t) := by
  rw [IntegrableOn,Measure.restrict_congr_set Ico_ae_eq_Icc.symm,layer_arcEntry h hs ht]
  exact ⟨arcEntry_integrable h hs ht _ _ _ _,arm_budget h hs ht hm ξ w l⟩

end UniqueCFT.Entropy.Sweep.Inner.Far
end
