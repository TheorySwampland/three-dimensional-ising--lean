module

public import UniqueCFT.Entropy.Loop.Splice.Loss
import Mathlib.Tactic.Linarith

/-! Localization to the physical loop range. Use the total radius
and the active radius as coordinates before testing the two labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open MeasureTheory Geometry Shoulder Set Filter

def region : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (1/2:ℝ) 6 ∧ z.2 ∈ Ioo (z.1/4) (3*z.1/4) ∧ z.2 ≤ 2*(z.1-z.2)}

theorem measurable_region : MeasurableSet region :=
  (measurable_fst measurableSet_Icc).inter
    (((measurableSet_lt (measurable_fst.div_const _) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_const.mul measurable_fst).div_const _))).inter
      (measurableSet_le measurable_snd (measurable_const.mul (measurable_fst.sub measurable_snd))))

def payment (S : Finset Site → ℝ) (N β : ℝ) :=
  region.indicator fun z => loss S N (z.1-z.2) z.2 β

theorem region_range {z : ℝ × ℝ} (hz : z ∈ region) :
    z ∈ Icc (1/2:ℝ) 6 ×ˢ Icc (0:ℝ) 6 :=
  ⟨hz.1,by linarith only [hz.1.1,hz.2.1.1],by linarith only [hz.1.2,hz.2.1.2]⟩

instance region_finite : IsFiniteMeasure (volume.restrict region) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (show region ⊆ Icc (1/2:ℝ) 6 ×ˢ Icc (0:ℝ) 6 from
    fun _ h => region_range h)).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne

variable {S : Finset Site → ℝ} {M N β : ℝ}

theorem observed_payment (hm : SiteBound S M) (N β : ℝ) :
    Observed (volume.restrict region) (fun z => loss S N (z.1-z.2) z.2 β) := by
  have hh := ae_restrict_mem (μ := volume) measurable_region
  have hs : Observed (volume.restrict region) Prod.fst :=
    ⟨measurable_fst,6,hh.mono (fun _ hz => (abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hz.1.1)).trans_le hz.1.2)⟩
  have hr : Observed (volume.restrict region) Prod.snd :=
    ⟨measurable_snd,6,hh.mono (fun _ hz =>
      (abs_of_nonneg (region_range hz).2.1).trans_le (region_range hz).2.2)⟩
  exact observed_loss hm (Observed.const _ _) (hs.sub hr) hr (Observed.const _ _)

theorem payment_measurable (hm : SiteBound S M) (N β : ℝ) :
    Measurable (payment S N β) :=
  (observed_payment hm N β).measurable.indicator measurable_region

theorem payment_integrable (hm : SiteBound S M) (N β : ℝ) :
    Integrable (payment S N β) :=
  IntegrableOn.integrable_indicator (observed_payment hm N β).integrable measurable_region

theorem payment_nonneg (S : Finset Site → ℝ) (N : ℝ) (hb : 0 ≤ β) (z : ℝ × ℝ) :
    0 ≤ payment S N β z := by
  by_cases hz : z ∈ region
  · rw [payment,indicator_of_mem hz]
    exact loss_nonneg S N (region_range hz).2.1
      (by linarith only [hz.1.1] : 0 ≤ z.1-z.2+z.2) hb
  rw [payment,indicator_of_notMem hz]

def slice (S : Finset Site → ℝ) (N β s : ℝ) := ∫ r, payment S N β (s,r)

theorem slice_eq (S : Finset Site → ℝ) (N β s : ℝ) :
    slice S N β s = ∫ r in Ioo (s/4) (3*s/4), payment S N β (s,r) := by
  rw [slice,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro r hr
  exact indicator_of_notMem (show (s,r) ∉ region from fun hz => hr hz.2.1) _

theorem slice_nonneg (S : Finset Site → ℝ) (N : ℝ) (hb : 0 ≤ β) (s : ℝ) :
    0 ≤ slice S N β s := integral_nonneg fun _ => payment_nonneg S N hb _

theorem slice_integral (hm : SiteBound S M) (N β : ℝ) :
    (∫ z, payment S N β z) = ∫ s in Icc (1/2:ℝ) 6, slice S N β s := by
  have hi : Integrable (payment S N β) (volume.prod volume) := payment_integrable hm N β
  have he (s : ℝ) (hs : s ∉ Icc (1/2:ℝ) 6) : slice S N β s = 0 :=
    integral_eq_zero_of_ae (.of_forall fun _ =>
      indicator_of_notMem (show (s,_) ∉ region from fun hz => hs hz.1) _)
  change (∫ z, payment S N β z ∂volume.prod volume) = _
  rw [integral_prod _ hi,setIntegral_eq_integral_of_forall_compl_eq_zero he]
  rfl

end UniqueCFT.Entropy.Sweep.Splice
end
