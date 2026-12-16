module

public import UniqueCFT.Entropy.Inner.Radius

/-! Parameter measurability for the two information readings. A finite
set of possible sites gives a joint integrable majorant for averaging
the cap losses in either order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Partition

variable {S : Finset Site → ℝ} {P : Set ℂ} {m : ℝ → ℂ → ℝ} {b ε : ℝ}

theorem measurable_weightedContact (S : Finset Site → ℝ) (u a : ℝ) (hm : Mask m ε) :
    Measurable (fun r => weightedContact S r (u*r) (a*r) (m r)) := by
  have h : Measurable (fun p : ℝ × (Circle × ℂ) =>
      capReading S (wing p.1 (-(u*p.1)) 0) p.1 (a*p.1) (m p.1) p.2) := by
    unfold capReading
    refine measurable_site_sum (measurable_wing_sites measurable_snd measurable_fst
      measurable_const (measurable_fst.const_mul a)) fun i => ?_
    exact (hm.measurable.comp (measurable_fst.prodMk
      ((measurable_position i).comp measurable_snd))).mul (measurable_siteGain S
        (measurable_wing_sites measurable_snd measurable_fst (measurable_fst.const_mul u).neg
          measurable_const) (measurable_capHistory measurable_snd measurable_fst i) i)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_probeInfo (h₀ : S ∅ = 0) (hP : Window P) (a : ℝ) :
    Measurable (fun r => probeInfo S P r (a*r)) := by
  have he (r : ℝ) : probeInfo S P r (a*r) = ∫ ω, sampleInfo S P (tube r 0 (a*r)) ω ∂law :=
    (sampleInfo_average h₀ hP (window_tube _ _ _)).2.symm
  simp_rw [he]
  have h : Measurable (fun p : ℝ × (Circle × ℂ) =>
      sampleInfo S P (tube p.1 0 (a*p.1)) p.2) :=
    (measurable_of_countable (fun x : Finset Site × Finset Site => cmi S x.1 ∅ x.2)).comp
      (((measurable_sites hP).comp measurable_snd).prodMk
        (measurable_tube_sites measurable_snd measurable_fst measurable_const
          (measurable_fst.const_mul a)))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_probeLoss (h₀ : S ∅ = 0) (hP : Window P) (u a : ℝ) (hm : Mask m ε) :
    Measurable (fun r => max (probeInfo S P r (a*r) - probeInfo S P r 0 -
      weightedContact S r (u*r) (a*r) (m r)) 0) := by
  have hz : Measurable (fun r => probeInfo S P r 0) := by
    simpa only [zero_mul] using measurable_probeInfo h₀ hP 0
  exact (((measurable_probeInfo h₀ hP a).sub hz).sub
    (measurable_weightedContact S u a hm)).max measurable_const

theorem integrable_lossSum (hb : SiteBound S b) (hP : Window P) (hm : Mask m ε)
    (a l R : ℝ) (T : Finset Site) :
    Integrable (Function.uncurry (lossSum S P m a T))
      ((volume.restrict (Ico l R)).prod law) := by
  have h : Measurable (Function.uncurry (lossSum S P m a T)) :=
    Finset.measurable_fun_sum T fun i _ =>
      measurable_entryLoss S hP hm a measurable_fst measurable_snd i
  refine Integrable.of_bound h.aestronglyMeasurable (T.card * (2*b)) ?_
  filter_upwards with p
  change ‖∑ i ∈ T, entryLoss S P m a p.1 p.2 i‖ ≤ _
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs]; exact entryLoss_abs hb hm _ _ _ _ _)

theorem measurable_capReading_param (S : Finset Site → ℝ) (hP : Window P)
    (a : ℝ) (hm : Mask m ε) :
    Measurable (fun p : ℝ × (Circle × ℂ) => capReading S P p.1 (a*p.1) (m p.1) p.2) := by
  unfold capReading
  refine measurable_site_sum (measurable_wing_sites measurable_snd measurable_fst
    measurable_const (measurable_fst.const_mul a)) fun i => ?_
  exact (hm.measurable.comp (measurable_fst.prodMk
    ((measurable_position i).comp measurable_snd))).mul (measurable_siteGain S
      ((measurable_sites hP).comp measurable_snd)
      (measurable_capHistory measurable_snd measurable_fst i) i)

end UniqueCFT.Entropy.Sweep.Inner
end
