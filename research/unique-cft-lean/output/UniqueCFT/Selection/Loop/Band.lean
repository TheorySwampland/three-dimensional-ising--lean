module

public import UniqueCFT.Selection.Loop.Growth

/-! Uniform upper estimate on a fixed angular band. No separate
small-mesh ray estimate or weighted integrability hypothesis is needed.
The cost of the time tail is independent of the angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Geometry MeasureTheory Filter Set Real Entropy Entropy.Sweep

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B β : ℝ} {X : Type*}
    {q : ℝ → (ℝ × ℝ) → SingleWing X} {S : Finset Site → ℝ}
    {a b c E D J L K U : ℝ}

theorem AnchoredProfile.work_bound (h : AnchoredProfile P χ q S β a c E D J L)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hs : LogEstimate S b K U) (hβ : β ∈ Ioc 0 P.η) (hp : β ≤ π / 2) :
    ∀ᵐ t, rawWork (labelLaw P.a P.b χ) q t ≤
      π⁻¹ * (growth P t + (SingleWing.intercept S K c + π * K * |t|)) := by
  have := hc.probability hn
  filter_upwards [h.linked.bound hβ hc, h.angle, h.aligned] with t hb ha hd
  have ht := integral_mono_of_nonneg (μ := labelLaw P.a P.b χ)
    (Eventually.of_forall fun z => mul_nonneg pi_pos.le (q t z).work_nonneg)
    (integrable_const (growth P t + (SingleWing.intercept S K c + π * K * |t|))) (by
      filter_upwards [hb, ha, hd] with z hz h₁ h₂
      exact (h₂.work_le hs (h₁.trans_le hp)).trans
        (add_le_add ((le_abs_self _).trans hz) le_rfl))
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at ht
  exact (le_inv_mul_iff₀ pi_pos).mpr ht

theorem AnchoredProfile.weighted_work (h : AnchoredProfile P χ q S β a c E D J L)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hs : LogEstimate S b K U) (hβ : β ∈ Ioc 0 P.η) (hp : β ≤ π / 2) :
    Weighted P.α (rawWork (labelLaw P.a P.b χ) q) 0 := by
  have he := ((growth_weighted P).add
    (weighted_linear P.kernel (SingleWing.intercept S K c) (π * K))).scale π⁻¹
  have hm : Measurable (fun v => timeKernel P.α v *
      rawWork (labelLaw P.a P.b χ) q (0 + v)) :=
    (measurable_kernel _).mul (h.work.comp (measurable_const.add measurable_id))
  apply Integrable.mono' he hm.aestronglyMeasurable
  filter_upwards [h.work_bound hc hn hs hβ hp] with t ht
  rw [zero_add, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (timeKernel_nonneg P.kernel _) (work_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left ht (timeKernel_nonneg P.kernel t)

/-- Intercept including the single common time-tail cost. -/
def bandConstant (P : AngularProfile) (K E J : ℝ) : ℝ :=
  constant K E J 0 + smooth P.α (fun u => |growth P u|) 0

theorem AnchoredProfile.upper (h : AnchoredProfile P χ q S β a c E D J L)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hs : LogEstimate S b K U) (hf : FixedCost a c E D L)
    (hβ : β ∈ Ioc 0 P.η) (hp : β ≤ π / 2) {t : ℝ} (ht : 0 ≤ t) :
    fixedAngle P.α P.a P.b χ P.U t β ≤
      bandConstant P K E J + coefficient a c E D L P.α * smooth P.α (straightLog S) t +
      12 * π * smooth P.α (rawWork (labelLaw P.a P.b χ) q) t := by
  have := hc.probability hn
  have hpos := hf.radius.trans_le hf.ordered
  have hb : 0 ≤ π * (3 * D * c + E * L) := by
    have he := hf.anchor
    have hd := hf.marginal
    have hl := hf.length
    positivity
  have ha : -max |log a| |log c| ≤ log a :=
    neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))
  have hc' : log c ≤ max |log a| |log c| := (le_abs_self _).trans (le_max_right _ _)
  have hh := (h.linked.weighted hβ hc hn).all P.kernel (h.linked.measurable hc hn) t
  have hw := (h.weighted_work hc hn hs hβ hp).all P.kernel h.work t
  rw [← h.linked.smooth_eq]
  apply (positive_upper P.kernel ht hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) pi_pos.le)
    (log_le_log hf.radius hf.ordered) ha hc' hs.entropy.measurable_straight
    hs.entropy.straight_nonneg (work_nonneg _ _) ((straight_prefix hs).weighted P.kernel t) hh hw
    (growth_weighted P) (h.linked.upper hβ hc hn) (fun z hz =>
      (h.anchored z hz).upper hs hf.radius hf.ordered hf.anchor hf.marginal hf.length)).trans_eq
  unfold bandConstant constant coefficient
  ring

end UniqueCFT.Selection.Loop
end
