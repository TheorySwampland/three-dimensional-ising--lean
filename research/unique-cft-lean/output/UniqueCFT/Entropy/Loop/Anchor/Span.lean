module

public import UniqueCFT.Entropy.Loop.ForceAverage
import Mathlib.Tactic.Linarith

/-! Physical sweep coordinates. Restriction to comparable labels
is applied before passing to volume on the sum and active radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open MeasureTheory Geometry Shoulder Set Filter

def sector : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc 1 4 ∧ z.2 ∈ Ioo (z.1/4) (3*z.1/4) ∧ z.2 ≤ 2*(z.1-z.2)}

theorem measurable_sector : MeasurableSet sector :=
  (measurable_fst measurableSet_Icc).inter
    (((measurableSet_lt (measurable_fst.div_const _) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_const.mul measurable_fst).div_const _))).inter
      (measurableSet_le measurable_snd (measurable_const.mul (measurable_fst.sub measurable_snd))))

def amount (S : Finset Site → ℝ) (N β : ℝ) :=
  sector.indicator fun z => anchorCost S N (z.1-z.2) z.2 β

theorem sector_range {z : ℝ × ℝ} (hz : z ∈ sector) :
    z ∈ Icc (1:ℝ) 4 ×ˢ Icc (0:ℝ) 4 :=
  ⟨hz.1,by linarith only [hz.1.1,hz.2.1.1],by linarith only [hz.1.2,hz.2.1.2]⟩

instance sector_finite : IsFiniteMeasure (volume.restrict sector) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (show sector ⊆ Icc (1:ℝ) 4 ×ˢ Icc (0:ℝ) 4 from
    fun _ h => sector_range h)).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne

variable {S : Finset Site → ℝ} {M N β : ℝ}

theorem observed_anchor (h : StripEntropy S M) (N : ℝ) (hb : 0 ≤ β) :
    Observed (volume.restrict sector) (fun z => anchorCost S N (z.1-z.2) z.2 β) := by
  have hh := ae_restrict_mem (μ := volume) measurable_sector
  have hs : Observed (volume.restrict sector) Prod.fst :=
    ⟨measurable_fst,4,hh.mono (fun _ hz => (abs_of_nonneg (zero_le_one.trans hz.1.1)).trans_le hz.1.2)⟩
  have hr : Observed (volume.restrict sector) Prod.snd :=
    ⟨measurable_snd,4,hh.mono (fun _ hz =>
      (abs_of_nonneg (sector_range hz).2.1).trans_le (sector_range hz).2.2)⟩
  exact Shoulder.observed_anchor h (Observed.const _ _) (hs.sub hr) hr hb

theorem amount_measurable (h : StripEntropy S M) (N : ℝ) (hb : 0 ≤ β) :
    Measurable (amount S N β) :=
  (observed_anchor h N hb).measurable.indicator measurable_sector

theorem amount_integrable (h : StripEntropy S M) (N : ℝ) (hb : 0 ≤ β) :
    Integrable (amount S N β) :=
  IntegrableOn.integrable_indicator (observed_anchor h N hb).integrable measurable_sector

theorem amount_nonneg (S : Finset Site → ℝ) (N β : ℝ) (z : ℝ × ℝ) :
    0 ≤ amount S N β z := by
  by_cases hz : z ∈ sector
  · rw [amount,indicator_of_mem hz,anchorCost,sub_add_cancel]
    exact mul_nonneg (zero_le_one.trans hz.1.1) (abs_nonneg _)
  rw [amount,indicator_of_notMem hz]

theorem amount_integral (h : StripEntropy S M) (N : ℝ) (hb : 0 ≤ β)
    {C : ℝ} (hu : ∀ s ∈ Icc (1:ℝ) 4, ∫ r in Ioo (s/4) (3*s/4), amount S N β (s,r) ≤ C) :
    (∫ z, amount S N β z) ≤ 3*C := by
  have hi : Integrable (amount S N β) (volume.prod volume) := amount_integrable h N hb
  have hs (s : ℝ) : (∫ r, amount S N β (s,r)) = ∫ r in Ioo (s/4) (3*s/4), amount S N β (s,r) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    exact indicator_of_notMem (show (s,r) ∉ sector from fun hz => hr hz.2.1) _
  have he (s : ℝ) (hs : s ∉ Icc (1:ℝ) 4) : (∫ r, amount S N β (s,r)) = 0 :=
    integral_eq_zero_of_ae (.of_forall fun _ =>
      indicator_of_notMem (show (s,_) ∉ sector from fun hz => hs hz.1) _)
  change (∫ z, amount S N β z ∂volume.prod volume) ≤ _
  rw [integral_prod _ hi, ←setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (integral_mono_ae hi.integral_prod_left.integrableOn (integrable_const C)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hz => (hs s).trans_le (hu s hz))).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : (1:ℝ) ≤ 4),smul_eq_mul]
  norm_num

end UniqueCFT.Entropy.Sweep.Anchor
end
