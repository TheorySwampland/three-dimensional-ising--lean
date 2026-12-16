module

public import UniqueCFT.Entropy.Loop.Fillet.Core
public import UniqueCFT.Entropy.Loop.Fillet.Charge
public import UniqueCFT.Entropy.Loop.Fillet.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform absolute bound on the left pressure over a bounded family
of radii. Integrable vertical slices then give an integrable flux on
the whole unbounded strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real MeasureTheory Set Filter TwoSided

variable {S : Finset Site → ℝ} {s u β v M η C : ℝ}

theorem UnitForce.joint_bound (hi : UnitForce S η) (h : StripEntropy S M)
    (hg : Balance S η) (hf : ForceControl (force S) η C)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hv : s ≤ v) :
    (∫ y in Ioi 0, |pressure S (Shoulder.joint s β u β) (-point s β y)|) ≤
      |stripCeiling S| + C*(1 + log (2 + v + u))^2 / u := by
  refine (hi.joint h hg hs hu hb).2.2.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_abs_self _) zero_le_two) (sub_nonneg.mpr (cos_le_one β))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos β) (abs_nonneg (stripCeiling S))]
  · rw [le_div_iff₀ hu,mul_comm]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs.le)
      (hf.nonneg _ _ hs hu _ hb)).trans ((hf.upper _ _ hs hu _ hb).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hf.constant
    have hn : 1 ≤ 2+s+u := by linarith only [hs,hu]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hn))
      (add_le_add_right (log_le_log (by positivity) (by linarith only [hv])) _) _

theorem measurable_full_flux (S : Finset Site → ℝ) {f V : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry f)) (hv : Measurable (Function.uncurry V)) :
    Measurable (Function.uncurry (flux S f V)) := by
  let D := fun p : ℝ × ℝ => under f p.1
  let z := fun p : ℝ × ℝ => Complex.mk p.2 (f p.1 p.2)
  have hd : MeasurableSet {p : (ℝ × ℝ) × ℂ | p.2 ∈ D p.1} :=
    measurableSet_lt (Complex.measurable_im.comp measurable_snd)
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk
        (Complex.measurable_re.comp measurable_snd)))
  have hz : Measurable z :=
    Complex.measurableEquivRealProd.symm.measurable.comp (measurable_snd.prodMk hm)
  exact hv.mul (TwoSided.measurable_pressure S (K := D) hd hz)

theorem measurable_height_flux (S : Finset Site → ℝ) {r d b : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hr : Measurable r) (hd : Measurable d) (hb : Measurable b)
    (hv : Measurable (Function.uncurry V)) :
    Measurable (Function.uncurry (flux S (fun t => height (r t) (d t) (b t)) V)) := by
  apply measurable_full_flux S _ hv
  exact measurable_height (hr.comp measurable_fst) (hd.comp measurable_fst)
    (hb.comp measurable_fst) measurable_snd

theorem integrable_flux_of_uniform {a b B : ℝ} {F : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hs : ∀ t ∈ Ioc a b, IntegrableOn (F t) (Iio 0) ∧
      (∫ x in Iio 0, |F t x|) ≤ B) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc a b)).prod
      (volume.restrict (Iio 0))) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hs t ht).1,?_⟩
  refine Integrable.of_bound (hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
    B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Function.uncurry,Real.norm_eq_abs]
  exact (hs t ht).2

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
