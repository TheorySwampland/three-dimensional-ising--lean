module

public import UniqueCFT.Selection.PotentialCapWeight
public import UniqueCFT.Selection.PotentialJump
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Combine the two aperture-dependent error weights before averaging
the isolated wedge. Only the weighted cap remainder needs to be finite.
The unweighted cap can have an infinite integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Interval

/-- Combined far-annulus and near-tip weight. -/
def capCharge (c q ε u θ : ℝ) := farCharge c ε u θ + nearCharge q ε u θ

/-- Explicit cost after averaging the physical angle. -/
def chargeFactor (p c q ε : ℝ) := 4 * p / c ^ 2 + ε ^ q

variable {p q c ε θ u : ℝ}

theorem capCharge.nonneg (c q : ℝ) (hε : 0 < ε) (hθ : 0 < θ) (hu : 0 ≤ u) :
    0 ≤ capCharge c q ε u θ :=
  add_nonneg (farCharge.nonneg c hε hθ hu) (nearCharge.nonneg q ε u hθ)

theorem capCharge.measurable {Ω : Type*} [MeasurableSpace Ω] {u θ : Ω → ℝ}
    (hu : Measurable u) (hθ : Measurable θ) (c q ε : ℝ) :
    Measurable (fun z => capCharge c q ε (u z) (θ z)) := by
  unfold capCharge farCharge nearCharge farEnd
  apply Measurable.add
  · apply Measurable.ite (measurableSet_le hu (by fun_prop)) (by fun_prop) measurable_const
  · apply Measurable.ite (measurableSet_le hθ (by fun_prop)) (by fun_prop) measurable_const

theorem capCharge.avg (hp : 0 < p) (hp' : p < 1) (hq : p ≤ q) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hθ : 0 < θ) :
    IntervalIntegrable (fun u => workDensity p u * capCharge c q ε u θ) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, workDensity p u * capCharge c q ε u θ) ≤
      chargeFactor p c q ε * capWeight p ε θ := by
  have hi := workDensity.integrable hp
  have hf : IntervalIntegrable (fun u => workDensity p u * farCharge c ε u θ) volume 0 1 := by
    refine interval_mul_bounded (B := ε / θ) hi ?_ ?_
    · unfold farCharge
      exact Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id') measurable_const
    · intro x hx
      rw [abs_of_nonneg (farCharge.nonneg c hε hθ hx.1.le)]
      unfold farCharge
      split
      · exact mul_le_of_le_one_right (div_pos hε hθ).le hx.2
      · exact (div_pos hε hθ).le
  let W := ε ^ q * capWeight p ε θ
  have hn : IntervalIntegrable (fun u => workDensity p u * nearCharge q ε u θ) volume 0 1 := by
    refine interval_mul_bounded (B := W) hi ?_ ?_
    · unfold nearCharge
      apply Measurable.ite _ measurable_const measurable_const
      exact measurableSet_le measurable_const (by fun_prop)
    · intro x hx
      rw [abs_of_nonneg (nearCharge.nonneg q ε x hθ)]
      exact nearCharge.bound hp hq hε hθ hx.2
  have he := intervalIntegral.integral_mono_on zero_le_one hn (hi.mul_const W)
    (fun u hu => mul_le_mul_of_nonneg_left (nearCharge.bound hp hq hε hθ hu.2)
      (workDensity.dominates hp hp' hu.1).1)
  rw [intervalIntegral.integral_mul_const, workDensity.mass hp, one_mul] at he
  simp only [capCharge, mul_add]
  refine ⟨hf.add hn, ?_⟩
  rw [intervalIntegral.integral_add hf hn, chargeFactor, add_mul]
  exact add_le_add (farCharge.average hp hp'.le hc hc' hε hθ) he

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {ϑ Z : Ω → ℝ}

/-- The transverse variables may include time and radius labels.
Tonelli's theorem is used before an unweighted angular mass is ever
introduced. -/
theorem capCharge.joint (hp : 0 < p) (hp' : p < 1) (hq : p ≤ q) (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hϑ : Measurable ϑ) (hZ : Measurable Z)
    (hn : ∀ᵐ z ∂μ, 0 < ϑ z ∧ 0 ≤ Z z)
    (hi : Integrable (fun z => capWeight p ε (ϑ z) * Z z) μ) :
    Integrable (fun w : ℝ × Ω => workDensity p w.1 * capCharge c q ε w.1 (ϑ w.2) * Z w.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) ∧
    (∫ u in (0 : ℝ)..1, ∫ z, workDensity p u * capCharge c q ε u (ϑ z) * Z z ∂μ) ≤
      chargeFactor p c q ε * ∫ z, capWeight p ε (ϑ z) * Z z ∂μ := by
  let σ := volume.restrict (Ioc (0 : ℝ) 1)
  let f (u : ℝ) (z : Ω) := workDensity p u * capCharge c q ε u (ϑ z) * Z z
  have hm : Measurable (Function.uncurry f) :=
    (((workDensity.measurable p).comp measurable_fst).mul
      (capCharge.measurable measurable_fst (hϑ.comp measurable_snd) c q ε)).mul
        (hZ.comp measurable_snd)
  have hright : ∀ᵐ z ∂μ, Integrable (fun u => f u z) σ ∧
      (∫ u, f u z ∂σ) ≤ chargeFactor p c q ε * (capWeight p ε (ϑ z) * Z z) ∧
      (∫ u, ‖f u z‖ ∂σ) = (∫ u, f u z ∂σ) := by
    filter_upwards [hn] with z hz
    obtain ⟨h₁, h₂⟩ := capCharge.avg hp hp' hq hc hc' hε hz.1
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (h₁.mul_const (Z z)), ?_, ?_⟩
    · unfold f σ
      rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ hz.2
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg
        (mul_nonneg (workDensity.dominates hp hp' hu.1.le).1
          (capCharge.nonneg c q hε hz.1 hu.1.le)) hz.2))
  have hbound := hi.const_mul (chargeFactor p c q ε)
  have hj : Integrable (Function.uncurry f) (σ.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨hright.mono fun _ hz => hz.1, ?_⟩
    refine hbound.mono' ?_ ?_
    · have hm' : StronglyMeasurable (Function.uncurry (fun u z => ‖f u z‖)) :=
        hm.stronglyMeasurable.norm
      exact hm'.integral_prod_left.aestronglyMeasurable
    · filter_upwards [hright] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hz.2.2.le.trans hz.2.1
  refine ⟨hj, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact (integral_integral_swap hj).le.trans (integral_mono_ae hj.integral_prod_right hbound
    (hright.mono fun _ hz => hz.2.1))

end UniqueCFT.Selection
end
