module

public import UniqueCFT.Entropy.Curve.Increment
public import UniqueCFT.Entropy.PlaneMixed
import Mathlib.Tactic.Ring

/-! Both endpoints carry quantum spins and spin readings. All entropy
terms are evaluated at the same placement before integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set

variable (ν : ProbabilityMeasure (Site → Bool))

def measuredSample (N : ℝ) (A L B R : Set ℂ) (ω : Circle × ℂ) :=
  mixedInfo ν (sites ω (magnify N A)) (sites ω (magnify N L))
    (sites ω (magnify N B)) (sites ω (magnify N R))

def measuredMean (N : ℝ) (A L B R : Set ℂ) :=
  ∫ ω, measuredSample ν N A L B R ω ∂law

variable {N : ℝ} {A L B R : Set ℂ}

theorem sites_scaled_union (hN : 0 < N) (ha : Window A) (hb : Window B) (ω : Circle × ℂ) :
    sites ω (magnify N (A ∪ B)) = sites ω (magnify N A) ∪ sites ω (magnify N B) := by
  rw [magnify,image_union]
  exact sites_union (ha.magnify hN).bounded (hb.magnify hN).bounded ω

theorem sites_scaled_empty (N : ℝ) (ω : Circle × ℂ) : sites ω (magnify N ∅) = ∅ := by
  rw [magnify,image_empty]
  ext i
  simp only [mem_sites Bornology.isBounded_empty,notMem_empty,Finset.notMem_empty]

theorem measuredSample_integrable (hN : 0 < N)
    (ha : Window A) (hl : Window L) (hb : Window B) (hr : Window R) :
    Integrable (measuredSample ν N A L B R) law := by
  have hi {A L : Set ℂ} (ha : Window A) (hl : Window L) :
      Integrable (fun ω => mixedEntropy ν (sites ω (magnify N A)) (sites ω (magnify N L))) law :=
    (integrable_sites (recordEntropy ν) (hl.magnify hN)).add
      (pinValue_integrable (Pinned.regionProfile ν) hN hl ha)
  have hu := ((hi ha hl).add (hi hb hr)).sub (hi (ha.union hb) (hl.union hr))
  apply hu.congr
  filter_upwards with ω
  simp only [measuredSample,mixedInfo,Pi.add_apply,Pi.sub_apply,
    sites_scaled_union hN ha hb,sites_scaled_union hN hl hr]

private theorem mean_four (hN : 0 < N) (ha : Window A) (hl : Window L)
    (hb : Window B) (hr : Window R) :
    (∫ ω, measuredSample ν N A L B R ω - measuredSample ν N A L ∅ R ω -
      measuredSample ν N ∅ L B R ω + measuredSample ν N ∅ L ∅ R ω ∂law) =
      measuredMean ν N A L B R - measuredMean ν N A L ∅ R -
        measuredMean ν N ∅ L B R + measuredMean ν N ∅ L ∅ R := by
  have h₁ := measuredSample_integrable ν hN ha hl hb hr
  have h₂ := measuredSample_integrable ν hN ha hl window_empty hr
  have h₃ := measuredSample_integrable ν hN window_empty hl hb hr
  have h₄ := measuredSample_integrable ν hN window_empty hl window_empty hr
  unfold measuredMean
  rw [← integral_sub' h₁ h₂,← integral_sub' (h₁.sub h₂) h₃,← integral_add' ((h₁.sub h₂).sub h₃) h₄]
  rfl

theorem pinReading_measured (hN : 0 < N) (ha : Window A) (hl : Window L)
    (hb : Window B) (hr : Window R) :
    pinReading (Pinned.regionProfile ν) N (L ∪ R) ∅ A B =
      measuredMean ν N A L B R - measuredMean ν N A L ∅ R -
        measuredMean ν N ∅ L B R + measuredMean ν N ∅ L ∅ R := by
  rw [pinReading,← mean_four ν hN ha hl hb hr]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [pinSample,sample,measuredSample,sites_scaled_union hN hl hr,sites_scaled_empty]
  exact info_joint_record ν _ _ _ _

theorem readReading_measured (hN : 0 < N) (ha : Window A) (hl : Window L)
    (hb : Window B) (hr : Window R) :
    readReading (Pinned.regionProfile ν) N (L ∪ R) A B =
      measuredMean ν N A L ∅ (R ∪ B) - measuredMean ν N A L ∅ R -
        measuredMean ν N ∅ L ∅ (R ∪ B) + measuredMean ν N ∅ L ∅ R := by
  have h₁ := measuredSample_integrable ν hN ha hl window_empty (hr.union hb)
  have h₂ := measuredSample_integrable ν hN ha hl window_empty hr
  have h₃ := measuredSample_integrable ν hN window_empty hl window_empty (hr.union hb)
  have h₄ := measuredSample_integrable ν hN window_empty hl window_empty hr
  rw [readReading,measuredMean,measuredMean,measuredMean,measuredMean,
    ← integral_sub' h₁ h₂,← integral_sub' (h₁.sub h₂) h₃,← integral_add' ((h₁.sub h₂).sub h₃) h₄]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Pi.add_apply,Pi.sub_apply,readSample,measuredSample,sites_scaled_union hN (hl.union hr) hb,
    sites_scaled_union hN hl hr,sites_scaled_union hN hr hb,sites_scaled_empty]
  exact gain_joint_record ν _ _ _ _

theorem mixedPair_measured (hN : 0 < N) (ha : Window A) (hb : Window B) (hr : Window R) :
    mixedPair (Pinned.regionProfile ν) N A B R = measuredMean ν N A ∅ B R := by
  rw [mixedPair,readReading,pinReading,measuredMean,← integral_add
    (readSample_integrable _ hN window_empty ha hr)
    (pinSample_integrable _ hN hr window_empty ha hb)]
  apply integral_congr_ae
  filter_upwards with ω
  have hz : recordEntropy ν ∅ = 0 := by
    rw [recordEntropy,Pinned.entropy_diagonal]
    simp
  simp only [readSample,pinSample,sample,cmi,measuredSample,mixedInfo,mixedEntropy,
    sites_scaled_empty,Finset.union_empty,Finset.empty_union,empty_union,hz,
    Pinned.regionProfile_empty]
  ring

end UniqueCFT.Entropy.Sweep.Curve
end
