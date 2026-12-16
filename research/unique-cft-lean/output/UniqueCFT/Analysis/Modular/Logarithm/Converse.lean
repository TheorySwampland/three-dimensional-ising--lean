module

public import UniqueCFT.Analysis.Modular.Logarithm.Fubini
public import UniqueCFT.Analysis.Modular.Logarithm.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The converse logarithmic moment test. At fixed spectral value the
scalar resolvent gap has constant sign on the entire integration ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter MeasureTheory Set
open scoped Real

variable {s : ℝ}

private theorem scalar_identity (hs : 0 < s) (hs' : s < 1) {t : ℝ} (ht : 0 < t) :
    scalarGap t s = (2*s-1) / ((1 - s + t * s) * (1 + t)) := by
  have h := denominator_pos ht (show s ∈ Axis from ⟨hs.le,hs'.le⟩)
  unfold scalarGap
  field_simp
  ring

theorem scalarGap_integrable (hs : 0 < s) (hs' : s < 1) :
    IntegrableOn (fun t => scalarGap t s) (Ioi 0) := by
  let c := min s (1-s)
  have hc : 0 < c := lt_min hs (sub_pos.mpr hs')
  have h₁ : c ≤ s := min_le_left _ _
  have h₂ : c ≤ 1-s := min_le_right _ _
  refine (integrable_error.const_mul (|2*s-1| / (4*c))).mono'
    (by unfold scalarGap; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp : 0 < t := ht
  have hd : 0 < 1 - s + t * s := denominator_pos hp ⟨hs.le,hs'.le⟩
  rw [scalar_identity hs hs' hp, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hd (by positivity))]
  calc
    _ ≤ |2*s-1| / (c * (1+t) * (1+t)) := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp

theorem scalarGap_abs_integral (hs : 0 < s) (hs' : s < 1) :
    (∫ t in Ioi (0 : ℝ), ‖scalarGap t s‖) = ‖-logRatio s‖ := by
  have hi := scalarGap_integrable hs hs'
  rw [← scalarGap_integral hs hs' hi]
  rcases le_total 0 (2*s-1) with h | h
  · have hp : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t => scalarGap t s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      rw [Pi.zero_apply, scalar_identity hs hs' ht]
      exact div_nonneg h (mul_nonneg (denominator_pos ht ⟨hs.le,hs'.le⟩).le (by positivity))
    rw [Real.norm_of_nonneg (integral_nonneg_of_ae hp)]
    exact integral_congr_ae (hp.mono fun _ ht => Real.norm_of_nonneg ht)
  · have hn : (fun t => scalarGap t s) ≤ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      rw [Pi.zero_apply, scalar_identity hs hs' ht]
      exact div_nonpos_of_nonpos_of_nonneg h
        (mul_nonneg (denominator_pos ht ⟨hs.le,hs'.le⟩).le (by positivity))
    rw [Real.norm_of_nonpos (integral_nonpos_of_ae hn), ← integral_neg]
    exact integral_congr_ae (hn.mono fun _ ht => Real.norm_of_nonpos ht)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

/-- Absolute integrability of the logarithm against the diagonal
spectral measure suffices for the resolvent expression. -/
theorem integrable_gap_of_angular
    (hi : Integrable (fun s => angular s.val) (spectral S x)) :
    IntegrableOn (gap S x) (Ioi 0) := by
  have hm : Integrable (fun s => -logRatio s.val) (spectral S x) := by
    simpa only [angular, div_mul_cancel₀ _ (by positivity : (2:ℝ) * π ≠ 0)] using
      hi.mul_const (2 * π)
  have hp : Integrable (fun z => scalarGap z.1 z.2.val)
      ((volume.restrict (Ioi (0 : ℝ))).prod (spectral S x)) := by
    refine (integrable_prod_iff' (by unfold scalarGap; fun_prop)).mpr ⟨?_,hm.norm.congr ?_⟩
    · filter_upwards [spectral_interior S x] with s hs
      exact scalarGap_integrable hs.1 hs.2
    · filter_upwards [spectral_interior S x] with s hs
      exact (scalarGap_abs_integral hs.1 hs.2).symm
  refine hp.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (gap_integral S x ht).symm

end UniqueCFT.Modular.Logarithm
end
