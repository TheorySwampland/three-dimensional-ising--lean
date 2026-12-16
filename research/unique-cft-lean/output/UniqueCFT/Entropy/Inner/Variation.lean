module

public import UniqueCFT.Entropy.Inner.Polar
import Mathlib.Tactic.Linarith

/-! The radial first variation of a finite probe. The two centers are
held fixed, and only the nonnegative contributions from the moving
forward cap are kept. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real Partition

variable {S : Finset Site → ℝ} {P : Set ℂ} {c l R s : ℝ}

theorem measurable_radial_root (S : Finset Site → ℝ) (hP : Window P) (s : ℝ) :
    Measurable (Function.uncurry (fun a z => rootedGain S P (radiusAt z s) a z)) := by
  have hr : Measurable (fun p : Circle × ℂ => radiusAt p.2 s) :=
    (measurable_snd.sub measurable_const).norm
  have ht : Measurable (fun p : Circle × ℂ => capTime (radiusAt p.2 s) p.2) :=
    (Complex.measurable_re.comp measurable_snd).sub (Real.continuous_sqrt.measurable.comp
      ((hr.pow_const 2).sub ((Complex.measurable_im.comp measurable_snd).pow_const 2)))
  exact measurable_siteGain S ((measurable_sites hP).comp measurable_rootSample)
    (measurable_tube_sites measurable_rootSample hr measurable_const ht) 0

theorem measurable_radial_density (S : Finset Site → ℝ) (hP : Window P) (s : ℝ) :
    Measurable (fun z => probeDensity S P (radiusAt z s) z) := by
  have h := (measurable_radial_root S hP s).comp
    (show Measurable (fun p : ℂ × Circle => (p.2, p.1)) from measurable_swap)
  simp only [Function.comp_def, Function.uncurry] at h
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem annulus_integral_le (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hb : SiteBound S c) (hP : Window P) (ht : 0 ≤ s) (hl : l ≤ R)
    (hd : Disjoint (tube R 0 s) P) :
    (∫ z in capAnnulus l R s, probeDensity S P (radiusAt z s) z) ≤
      probeInfo S P R s - probeInfo S P l s := by
  let g (a : Circle) (z : ℂ) := rootedGain S P (radiusAt z s) a z
  have hg : Measurable (Function.uncurry g) := measurable_radial_root S hP s
  have hg' (a z) : |g a z| ≤ 2*c := siteGain_abs hb _ _ _
  obtain ⟨hi, he⟩ := sampleInfo_average h₀ hP (window_tube R 0 s)
  obtain ⟨hj, hf⟩ := sampleInfo_average h₀ hP (window_tube l 0 s)
  have hw := window_capAnnulus l R s
  unfold probeDensity
  rw [← integral_scoreSum hg hg' hw, probeInfo, probeInfo, mutualCost, mutualCost,
    ← he, ← hf, ← integral_sub hi hj]
  refine integral_mono_ae (integrable_scoreSum hg hg' hw) (hi.sub hj) ?_
  filter_upwards [ae_annulus_solo ht l R] with ω hω
  refine le_trans (le_of_eq ?_) (annulus_sum_le h hP ht hl hd hω)
  refine Finset.sum_congr rfl fun i hi' => ?_
  have hz := (mem_sites hw.bounded).mp hi'
  unfold g
  rw [rootedGain_position hs hP, capHistory, arrival, capTime_radiusAt hz.1,
    radialClock, radialTime_annulus ht hz]

/-- Integrated radial first variation. The horizontal counterpart is
`probeInfo_horizontal`. Both formulas use the same finite probe. -/
theorem probeInfo_radial (h : Submodular S) (hs : TranslationInvariant S)
    (h₀ : S ∅ = 0) (hb : SiteBound S c) (hP : Window P)
    (ht : 0 ≤ s) (hl : 0 < l) (hR : l ≤ R) (hd : Disjoint (tube R 0 s) P) :
    (∫ r in Ico l R, ∫ θ in Ioo 0 π, r * probeDensity S P r (capPoint r s θ)) ≤
      probeInfo S P R s - probeInfo S P l s := by
  have he := annulus_integral_le h hs h₀ hb hP ht hR hd
  rw [integral_annulus hl hR s (measurable_radial_density S hP s)
    (fun z => probeDensity_abs_le hb hP _ z)] at he
  refine le_trans (le_of_eq ?_) he
  refine setIntegral_congr_fun measurableSet_Ico fun r hr => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [radiusAt_capPoint (hl.trans_le hr.1)]

end UniqueCFT.Entropy.Sweep.Inner
end
