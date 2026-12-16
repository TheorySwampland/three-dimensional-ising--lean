module

public import UniqueCFT.Selection.Loop.LinearTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint integrability and error control under the common law of
the two radii, the arc phase and the physical scale displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Remote

open Real Set MeasureTheory Entropy Entropy.Sweep

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M T y c ε κ h C : ℝ}

def bill (S : Finset Site → ℝ) (T y c κ h : ℝ) (Q : AngularProbe P Ω) (a : RollPoint) :=
  π*(∫ s in (0:ℝ)..(h*Q.weight a.2), rate S (exp (T+a.1.1)) y c (κ*s) a.2)

theorem bill_integrable (hs : StripEntropy S M) (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C)
    (hk : κ ∈ Icc 0 1) (hh : 0 ≤ h) (hw : h*C ≤ 1/8) (T y c : ℝ) :
    Integrable (bill S T y c κ h Q) Q.rollLaw := by
  have := Q.rollLaw_finite
  let D := exp (T+1)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (h*C))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let A := {p : RollPoint × ℝ | p.2 ∈ Ioc 0 (h*Q.weight p.1.2)}
  let F (p : RollPoint × ℝ) := rate S (exp (T+p.1.1.1)) y c (κ*p.2) p.1.2
  have hm : Measurable F :=
    rate_measurable (measurable_exp.comp (measurable_const.add measurable_fst.fst.fst))
      (measurable_const.mul measurable_snd) measurable_fst.snd S y c
  have ha : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_const.mul (Q.weight_smooth.continuous.measurable.comp measurable_fst.snd)))
  have hi : Integrable F (Q.rollLaw.prod μ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (D^2*5*(2*M))
    have ht : ∀ᵐ s ∂μ, s ∈ Ioc 0 (h*C) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae Q.rollLaw_ae,
      Measure.quasiMeasurePreserving_snd.ae ht] with p hp ht'
    have hn : exp (T+p.1.1.1) ∈ Icc 0 D :=
      ⟨(exp_pos _).le,exp_le_exp.mpr (add_le_add_right hp.1.1.2 T)⟩
    rw [Real.norm_eq_abs]
    exact rate_bound hs.site hn (displacement hk hw ht') hp.2 y c
  apply (((hi.indicator ha).integral_prod_left).const_mul π).congr
  filter_upwards with a
  change π*(∫ s in Ioc 0 (h*C),
    (Ioc 0 (h*Q.weight a.2)).indicator (fun s => F (a,s)) s) = bill S T y c κ h Q a
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
    (Ioc_subset_Ioc le_rfl (mul_le_mul_of_nonneg_left (hB a.2) hh)),
    bill,intervalIntegral.integral_of_le (mul_nonneg hh (hQ.weight_nonneg _))]

theorem bill_le (hs : StripEntropy S M) (hQ : Q.Centered) (hC : 0 < C)
    (hB : ∀ z, Q.weight z ≤ C) (hc : 0 < c) (hk : κ ∈ Icc 0 1)
    (hh : 0 ≤ h) (hw : h*C ≤ 1/8) (hε : 0 < ε)
    (he : (∫ r in Ioc (1/8) 5, radial S (exp T) y c r) ≤ ε/C) :
    (∫ a, bill S T y c κ h Q a ∂Q.rollLaw) ≤
      π*(Q.rollBase.real univ+1)*(ε*h) := by
  have := Q.rollBase_finite
  have := contacts_finite
  have hi : Integrable (bill S T y c κ h Q) (Q.rollBase.prod (volume.restrict contacts)) :=
    bill_integrable hs hQ hB hk hh hw T y c
  rw [AngularProbe.rollLaw,integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const (π*(ε*h))) ?_).trans ?_
  · filter_upwards [Q.rollBase_ae] with a ha
    unfold bill
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (variable_time hs hc ha.1 hk hC hh hε he
      (w := Q.weight) (fun z _ => ⟨⟨hQ.weight_nonneg _,hB _⟩,
        (mul_le_mul_of_nonneg_left (hB z) hh).trans hw⟩)) pi_pos.le
  rw [integral_const,smul_eq_mul]
  have ht := mul_nonneg pi_pos.le (mul_nonneg hε.le hh)
  linarith only [ht]

end UniqueCFT.Selection.Loop.Remote
end
