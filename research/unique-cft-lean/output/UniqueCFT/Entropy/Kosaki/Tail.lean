module

public import UniqueCFT.Entropy.Kosaki.Scalar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar integral estimate for the error when the first density is
changed. Near zero the singularity is integrable. Beyond the cutoff
a state-independent inverse-square bound is sufficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory
open scoped Topology

variable {δ K T a : ℝ}

private theorem error_integral (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hT : 0 < T) :
    IntegrableOn (fun t => δ * (Real.sqrt K / Real.sqrt t + K / 4)) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, δ * (Real.sqrt K / Real.sqrt t + K / 4)) =
      δ * (2 * Real.sqrt (K * T) + K * T / 4) := by
  let F (x : ℝ) := δ * (2 * Real.sqrt K * Real.sqrt x + K * x / 4)
  have hc : ContinuousOn F (Icc 0 T) :=
    (continuous_const.mul ((continuous_const.mul Real.continuous_sqrt).add
      ((continuous_const.mul continuous_id).div_const 4))).continuousOn
  have hd (x : ℝ) (hx : x ∈ Ioo 0 T) :
      HasDerivAt F (δ * (Real.sqrt K / Real.sqrt x + K / 4)) x := by
    have h := (((Real.hasDerivAt_sqrt hx.1.ne').const_mul (2 * Real.sqrt K)).add
      (((hasDerivAt_id' x).const_mul K).div_const 4)).const_mul δ
    refine h.congr_deriv ?_
    have hn := (Real.sqrt_pos.mpr hx.1).ne'
    field_simp
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (fun _ _ => by positivity)
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hT.le hc hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hi)]
  simp [F, Real.sqrt_mul hK, mul_assoc]

/-- The inverse-square envelope beyond a positive cutoff. -/
theorem tail_integral (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi T) ∧
      (∫ t in Ioi T, 1 / t ^ 2) = 1 / T := by
  have hd (x : ℝ) (hx : x ∈ Ici T) :
      HasDerivAt (fun t : ℝ => -t⁻¹) (1 / x ^ 2) x := by
    simpa only [Pi.inv_def, Pi.neg_def, neg_div, neg_neg] using
      ((hasDerivAt_id' x).inv (hT.trans_le hx).ne').neg
  have hl : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) hl
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl, zero_sub, neg_neg, one_div]

/-- Integrating two pointwise bounds costs no dimension-dependent factor. -/
theorem integral_le_of_cutoff {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hT : 0 < T)
    (hnear : ∀ t : ℝ, 0 < t → f t ≤ 1 / (a + t) - 1 / (1 + t) +
      δ * (Real.sqrt K / Real.sqrt t + K / 4))
    (hfar : ∀ t : ℝ, 0 < t → f t ≤ 1 / t - 1 / (1 + t)) :
    (∫ t in Ioi (0 : ℝ), f t) ≤
      -Real.log a + δ * (2 * Real.sqrt (K * T) + K * T / 4) + 1 / T := by
  let g (t : ℝ) := f t - (1 / (a + t) - 1 / (1 + t))
  have hg : IntegrableOn g (Ioi 0) := hf.sub (integrableOn_sub ha)
  have he : (∫ t in Ioi (0 : ℝ), g t) = (∫ t in Ioi (0 : ℝ), f t) - -Real.log a := by
    unfold g
    rw [MeasureTheory.integral_sub hf (integrableOn_sub ha), integral_sub ha]
  have hs : IntegrableOn g (Ioc 0 T) := hg.mono_set Ioc_subset_Ioi_self
  have hl : IntegrableOn g (Ioi T) := hg.mono_set (Ioi_subset_Ioi hT.le)
  obtain ⟨hi, hv⟩ := error_integral hδ hK hT
  obtain ⟨hj, hw⟩ := tail_integral hT
  have h₁ := setIntegral_mono_on hs hi measurableSet_Ioc (fun t ht => by
    unfold g
    linarith only [hnear t ht.1])
  have h₂ := setIntegral_mono_on hl hj measurableSet_Ioi (fun t ht => by
    have ht' := hT.trans ht
    have hb : 1 / t - 1 / (1 + t) ≤ 1 / t ^ 2 := by
      field_simp
      linarith
    have hc := one_div_le_one_div_of_le (add_pos ha ht') (add_le_add_left ha' t)
    unfold g
    linarith only [hfar t ht', hb, hc])
  rw [hv] at h₁
  rw [hw] at h₂
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs hl
  rw [Ioc_union_Ioi_eq_Ioi hT.le, he] at hsplit
  linarith

end UniqueCFT.Entropy.Kosaki
end
