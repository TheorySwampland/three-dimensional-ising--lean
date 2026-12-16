module

public import UniqueCFT.Entropy.Inner.Profile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Joint measurability of the angular profile in radius, arm length
and angle. The limiting charge is obtained through integer arm lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {X : Type*} [MeasurableSpace X] {S : Finset Site → ℝ} {c : ℝ}
    {r v θ : X → ℝ} {z : X → ℂ} {w : ℝ → ℝ}

theorem measurable_frontDensity_params (S : Finset Site → ℝ) (hr : Measurable r)
    (hz : Measurable z) : Measurable (fun x => frontDensity S (r x) (z x)) := by
  have ht : Measurable (fun x => capTime (r x) (z x)) :=
    (Complex.measurable_re.comp hz).sub (Real.continuous_sqrt.measurable.comp
      ((hr.pow_const 2).sub ((Complex.measurable_im.comp hz).pow_const 2)))
  have h : Measurable (fun p : X × Circle => increment S 0
      (sites (rootSample p.2 (z p.1)) (tube (r p.1) 0 (capTime (r p.1) (z p.1))))) :=
    (measurable_of_countable (increment S 0)).comp (measurable_tube_sites
      (measurable_rootSample.comp (measurable_snd.prodMk (hz.comp measurable_fst)))
      (hr.comp measurable_fst) measurable_const (ht.comp measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_capCharge_params (h : StripEntropy S c) (hr : Measurable r)
    (hv : Measurable v) (ht : Measurable θ) :
    Measurable (fun x => capCharge S (r x) (v x) (θ x)) :=
  ((hr.pow_const 2).mul (continuous_sin.measurable.comp ht)).mul
    (((rootMean_antitone h.submod h.site).measurable.comp hr).sub
      (measurable_frontDensity_params S hr (measurable_capPoint hr (hv.mul hr) ht)))

theorem measurable_fullCharge_params (h : StripEntropy S c) (hr : Measurable r)
    (ht : Measurable θ) : Measurable (fun x => fullCharge S (r x) (θ x)) :=
  Measurable.iSup fun n : ℕ =>
    measurable_capCharge_params h hr (measurable_const (a := (n : ℝ))) ht

theorem measurable_profileRemainder (h : StripEntropy S c) (hr : Measurable r)
    (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => profileRemainder S (r x) w (v x)) := by
  have hm : Measurable (fun p : X × ℝ => w p.2 *
      (fullProfile S (r p.1) p.2 - capProfile S (r p.1) (v p.1) p.2)) :=
    (hw.comp measurable_snd).mul
      (((measurable_fullCharge_params h (hr.comp measurable_fst) measurable_snd).const_mul 2).sub
        ((measurable_capCharge_params h (hr.comp measurable_fst) (hv.comp measurable_fst)
          measurable_snd).const_mul 2))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end UniqueCFT.Entropy.Sweep.Inner
end
