module

public import UniqueCFT.Selection.PotentialFillet
public import UniqueCFT.Selection.Loop.Isolated
import Mathlib.Tactic.Linarith

/-! The free radial slope is jointly measurable and bounded above by
twice the full straight reading. An integrable lower estimate can
therefore be averaged before differentiating the potential table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open MeasureTheory Set Filter Real Entropy Entropy.Sweep Entropy.Sweep.Shoulder Loop

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Finset Site → ℝ} {M t β : ℝ} {s u : X → ℝ}

theorem between_integrable {g : X → ℝ}
    (hs : Integrable s μ) (hu : Integrable u μ) (hg : Measurable g)
    (hl : ∀ᵐ x ∂μ, s x ≤ g x) (hr : ∀ᵐ x ∂μ, g x ≤ u x) :
    Integrable g μ := by
  apply (hs.abs.add hu.abs).mono' hg.aestronglyMeasurable
  filter_upwards [hl,hr] with x hx hy
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  exact ⟨by linarith only [hx,neg_abs_le (s x),abs_nonneg (u x)],
    by linarith only [hy,le_abs_self (u x),abs_nonneg (s x)]⟩

theorem deficit_measurable (h : StripEntropy S M) (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x => deficit S (s x) (u x)) := by
  let A := {z : X × ℝ | z.2 ∈ Ioc 0 (u z.1)}
  let f (z : X × ℝ) := filletWeight (u z.1) z.2 * isolated S (s z.1) (u z.1) z.2
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hu.comp measurable_fst))
  have hw : Measurable (fun z : X × ℝ => filletWeight (u z.1) z.2) := by
    unfold filletWeight
    simp only [tan_eq_sin_div_cos]
    fun_prop
  have hr : Measurable (fun z : X × ℝ => s z.1) := hs.comp measurable_fst
  have hb : Measurable (fun z : X × ℝ => u z.1) := hu.comp measurable_fst
  have hf : Measurable f :=
    hw.mul (((rootMean_antitone h.submod h.site).measurable.comp hr).sub
      (TwoSided.measurable_pressure S (measurable_left hr hb)
        (measurable_point hr hb (measurable_rise hr measurable_snd)).neg))
  have hi : Measurable (Function.uncurry (fun x θ => A.indicator f (x,θ))) := hf.indicator ha
  have he (x : X) : deficit S (s x) (u x) = 2 * s x ^ 2 * ∫ θ, A.indicator f (x,θ) := by
    rw [deficit, ←integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  exact (measurable_const.mul (hs.pow_const 2)).mul hi.stronglyMeasurable.integral_prod_right.measurable

theorem freeSlope_measurable (h : StripEntropy S M) (hu : Measurable u) (hs : Measurable s) :
    Measurable (fun x => freeSlope S (u x) (s x)) := by
  have hm : Measurable (fun x => tangentFactor (u x)) := by
    simp only [tangentFactor,tan_eq_sin_div_cos]
    fun_prop
  exact (hm.mul ((h.measurable_straight.comp hs).sub ((pair_continuous h).measurable.comp hs))).sub
    ((deficit_measurable h (measurable_exp.comp hs) hu).div hu)

theorem freeSlope_smooth (h : StripEntropy S M) (hu : Measurable u) (α t : ℝ) :
    Measurable (fun x => smooth α (freeSlope S (u x)) t) := by
  have hm : Measurable (Function.uncurry (fun x v =>
      timeKernel α v * freeSlope S (u x) (t+v))) :=
    ((measurable_kernel α).comp measurable_snd).mul
      (freeSlope_measurable h (hu.comp measurable_fst) (measurable_const.add measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem freeSlope_upper (h : StripEntropy S M) (he : ExteriorDecay S)
    (hb : β ∈ Ioc 0 1) (hp : β < π) (hx : 0 ≤ pairLog S t) :
    freeSlope S β t ≤ 2 * straightLog S t := by
  have hd : 0 ≤ deficit S (exp t) β := by
    refine mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have ht := Ioc_subset_Icc_self hθ
    exact mul_nonneg (filletWeight_nonneg ⟨hb.1,hp⟩ ht)
      (isolated_nonneg h he (exp_pos _) hb.1 hp ht)
  obtain ⟨hl,hr⟩ := tangentFactor_bounds hb
  exact (sub_le_self _ (div_nonneg hd hb.1.le)).trans
    ((mul_le_mul_of_nonneg_left (sub_le_self _ hx) (zero_le_one.trans hl)).trans
      (mul_le_mul_of_nonneg_right (hr.trans (by linarith only [hb.2])) (h.straight_nonneg _)))

end UniqueCFT.Selection.WingMotion
end
