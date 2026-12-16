module

public import UniqueCFT.Entropy.Loop.TorqueDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! An integrable majorant covers a fixed middle band and the two
unbounded straight rays. A separately controlled terminal interval is
discarded after taking its integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter
open scoped Topology

variable {M K T : ℝ} {L : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

def major (M K T y : ℝ) := if y ≤ T then M+M else 8*K*tailBound (y-T)

theorem major_nonneg (hm : 0 ≤ M) (hk : 0 ≤ K) (T y : ℝ) : 0 ≤ major M K T y := by
  rw [major]
  split
  · exact add_nonneg hm hm
  next h =>
    exact mul_nonneg (mul_nonneg (by norm_num) hk) (tailBound_nonneg (sub_nonneg.mpr
      (le_of_not_ge h)))

theorem major_integrable (M K : ℝ) (hT : 0 < T) :
    IntegrableOn (major M K T) (Ioi 0) := by
  have hi : IntegrableOn (major M K T) (Ioc 0 T) := by
    apply (integrable_const (M+M)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (ite_eq_left hy.2).symm
  have hh : IntegrableOn (fun y => tailBound (y-T)) (Ioi T) := by
    have ht := (measurePreserving_add_right volume (-T)).integrableOn_comp_preimage
      (measurableEmbedding_addRight _) (s := Ioi (0:ℝ)) (f := tailBound)
    rw [show (fun x => x + -T) ⁻¹' Ioi (0:ℝ) = Ioi T by ext; simp] at ht
    simpa only [Function.comp_def,sub_eq_add_neg] using (ht.mpr (tailBound_integrable le_rfl))
  have hj : IntegrableOn (major M K T) (Ioi T) := by
    apply (hh.const_mul (8*K)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (ite_eq_right (not_le.mpr hy)).symm
  rw [←Ioc_union_Ioi_eq_Ioi hT.le]
  exact hi.union hj

theorem core_convergence (hT : 0 < T) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hl : Tendsto L atTop atTop) (hf : ∀ n, Measurable (g n))
    (hg : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => g n y) atTop (𝓝 (G y)))
    (hu : ∀ n y, 0 < y → y ≤ T+L n/2 → |g n y| ≤ major M K T y) :
    IntegrableOn G (Ioi 0) ∧
      Tendsto (fun n => ∫ y in Ioc 0 (T+L n/2), g n y) atTop (𝓝 (∫ y in Ioi 0, G y)) := by
  let F n := (Ioc 0 (T+L n/2)).indicator (g n)
  let μ := volume.restrict (Ioi (0:ℝ))
  have h₁ (n) : AEStronglyMeasurable (F n) μ :=
    ((hf n).indicator measurableSet_Ioc).aestronglyMeasurable
  have h₂ (n) : ∀ᵐ y ∂μ, ‖F n y‖ ≤ major M K T y := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Ioc 0 (T+L n/2)
    · unfold F; rw [indicator_of_mem hy,Real.norm_eq_abs]
      exact hu n y hy.1 hy.2
    unfold F; rw [indicator_of_notMem hy,norm_zero]
    exact major_nonneg hm hk _ _
  have h₃ : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (G y)) := by
    filter_upwards [hg,ae_restrict_mem measurableSet_Ioi] with y hy hy'
    apply hy.congr'
    filter_upwards [hl.eventually (eventually_ge_atTop (2*(y-T)))] with n hn
    exact (indicator_of_mem (show y ∈ Ioc 0 (T+L n/2) from ⟨hy',by linarith⟩) (g n)).symm
  have h₄ := major_integrable M K hT
  have h₅ := tendsto_integral_of_dominated_convergence (major M K T) h₁ h₄ h₂ h₃
  have hG : Integrable G μ := by
    apply h₄.mono' (aestronglyMeasurable_of_tendsto_ae atTop h₁ h₃)
    filter_upwards [h₃,ae_all_iff.mpr h₂] with y hy hh
    exact le_of_tendsto hy.norm (Eventually.of_forall hh)
  refine ⟨hG,?_⟩
  refine h₅.congr' (Eventually.of_forall fun n => ?_)
  change (∫ y in Ioi (0:ℝ), (Ioc 0 (T+L n/2)).indicator (g n) y) = _
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

end UniqueCFT.Entropy.Sweep.Flux
end
