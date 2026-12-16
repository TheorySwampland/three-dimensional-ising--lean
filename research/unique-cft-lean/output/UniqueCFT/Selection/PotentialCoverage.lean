module

public import UniqueCFT.Selection.PotentialCharge
public import UniqueCFT.Selection.Inner.Cut
public import UniqueCFT.Selection.Inner.Polygon.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular mass which keeps a given straight-arm ray. On the
first half of the angular range the power density gives an explicit
lower bound. Beyond that range the full work mass is retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter Entropy.Sweep.Inner FiniteArm

def kept (p ε θ u : ℝ) := if ε*u/2 < θ then workDensity p u else 0

variable {p ε θ u : ℝ}

theorem kept_measurable {X : Type*} [MeasurableSpace X] {θ u : X → ℝ}
    (p ε : ℝ) (hθ : Measurable θ) (hu : Measurable u) :
    Measurable (fun x => kept p ε (θ x) (u x)) :=
  Measurable.ite (measurableSet_lt ((measurable_const.mul hu).div_const _) hθ)
    ((workDensity.measurable p).comp hu) measurable_const

theorem kept_bounds (hp : 0 < p) (hp' : p < 1) (ε θ : ℝ) (hu : 0 ≤ u) :
    0 ≤ kept p ε θ u ∧ kept p ε θ u ≤ workDensity p u := by
  have hn := (workDensity.dominates hp hp' hu).1
  unfold kept
  split
  · exact ⟨hn,le_rfl⟩
  exact ⟨le_rfl,hn⟩

theorem workDensity.finite (hp : 0 < p) :
    IntegrableOn (workDensity p) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (workDensity.integrable hp)

theorem workDensity.total (hp : 0 < p) :
    (∫ u in Ioc (0:ℝ) 1, workDensity p u) = 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,workDensity.mass hp]

theorem kept_integrable (hp : 0 < p) (hp' : p < 1) (ε θ : ℝ) :
    IntegrableOn (kept p ε θ) (Ioc 0 1) := by
  apply (workDensity.finite hp).mono_nonneg
    (kept_measurable p ε measurable_const measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (kept_bounds hp hp' ε θ hu.1.le).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (kept_bounds hp hp' ε θ hu.1.le).2

theorem kept_lower (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) (hθ : 0 < θ) :
    retainedCut p ε p θ ≤ ∫ u in Ioc 0 1, kept p ε θ u := by
  rcases le_total (ε/2) θ with h | h
  · refine (retainedCut_bounds hp.le hε hθ.le hp.le hp'.le).2.trans_eq ?_
    refine (workDensity.total hp).symm.trans ?_
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have ht := mul_lt_of_lt_one_right hε hu.2
    exact (ite_eq_left (show ε*u/2 < θ by linarith only [ht,h])).symm
  have hv := div_pos hθ hε
  have hh : θ/ε ≤ 1/2 := by
    rw [div_le_div_iff₀ hε two_pos]
    linarith only [h]
  have ht : θ/ε ≤ 1 := hh.trans (by norm_num)
  have he := sub_pos.mpr hp'
  have ha := angleMass.positive hp
  have hi := (integrable_power (by linarith only [hp] : -1 < p-1) hv.le).const_mul
    ((1-p) * (angleMass p)⁻¹)
  have hm := integral_mono_ae hi
    ((kept_integrable hp hp' ε θ).mono_set (Ioc_subset_Ioc_right ht)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hl := (le_inv_mul_iff₀ he).mp (workDensity.dominates hp hp' hu.1.le).2
      rw [powerDensity,angleCut.lower (hu.2.trans hh),mul_one] at hl
      have hx := (le_div_iff₀ hε).mp hu.2
      rw [kept,ite_eq_left (show ε*u/2 < θ by linarith only [hθ,hx]),mul_assoc]
      exact hl)
  rw [integral_const_mul,integral_power (by linarith only [hp]) hv.le,sub_add_cancel] at hm
  have hm' := setIntegral_mono_set (kept_integrable hp hp' ε θ) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (kept_bounds hp hp' ε θ hu.1.le).1)
    (.of_forall fun _ hx => Ioc_subset_Ioc_right ht hx)
  rw [retainedCut_small hp.le hε hθ (by linarith only [h,hε])]
  have hl : p ≤ (angleMass p)⁻¹ := by
    rw [←one_div,le_div_iff₀ ha,mul_comm]
    exact (le_div_iff₀ hp).mp (angleMass.bounds hp).2
  refine le_trans ?_ (hm.trans hm')
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact (mul_div_cancel₀ _ hp.ne').symm.le.trans
    (mul_le_mul_of_nonneg_right hl (by positivity))

theorem kept_reserve (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) (hθ : 0 < θ) (d : ℝ) :
    retainedCut p ε d θ + (d-p) * capWeight p ε θ ≤ ∫ u in Ioc 0 1, kept p ε θ u := by
  refine le_trans ?_ (kept_lower hp hp' hε hθ)
  unfold retainedCut
  exact le_of_eq (by ring)

end UniqueCFT.Selection
end
