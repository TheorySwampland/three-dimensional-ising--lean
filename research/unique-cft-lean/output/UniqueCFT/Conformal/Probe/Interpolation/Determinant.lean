module

public import UniqueCFT.Conformal.Probe.Interpolation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Jacobian bounds in any finite-dimensional norm. A perturbation
smaller than half the identity transports the unit ball between the
balls of radii one half and two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (ν : Measure X) [IsAddHaarMeasure ν]

include ν

theorem det_near_id {L : X →L[ℝ] X}
    (hL : ‖L - ContinuousLinearMap.id ℝ X‖ ≤ 1 / 2) :
    1 ≤ (2 : ℝ) ^ Module.finrank ℝ X * |L.det| ∧
    |L.det| ≤ (2 : ℝ) ^ Module.finrank ℝ X := by
  have hbound (x : X) : ‖x‖ ≤ 2 * ‖L x‖ ∧ ‖L x‖ ≤ 2 * ‖x‖ := by
    have he : ‖L x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ :=
      ((L - ContinuousLinearMap.id ℝ X).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hu := norm_add_le (L x - x) x
    have hv := norm_sub_le (L x) (L x - x)
    rw [sub_add_cancel] at hu
    rw [sub_sub_cancel] at hv
    constructor <;> linarith [norm_nonneg x]
  let A := L.toLinearMap
  have hi : Function.Injective A := by
    intro x y h
    have hv := (hbound (x - y)).1
    change L x = L y at h
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at hv
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)
  have hs := LinearMap.surjective_of_injective hi
  have h₁ : ball (0 : X) 1 ⊆ A '' ball 0 2 := by
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball, dist_zero_right] at hy ⊢
    change ‖L x‖ < 1 at hy
    linarith [(hbound x).1]
  have h₂ : A '' ball 0 1 ⊆ ball (0 : X) 2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball, dist_zero_right] at hx ⊢
    change ‖L x‖ < 2
    linarith [(hbound x).2]
  have hpos : 0 < ν.real (ball (0 : X) 1) := ENNReal.toReal_pos
    (measure_ball_pos ν 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have ha (s : Set X) : ν.real (A '' s) = |L.det| * ν.real s := by
    rw [Measure.real, Measure.real, addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hb : ν.real (ball (0 : X) 2) =
      (2 : ℝ) ^ Module.finrank ℝ X * ν.real (ball 0 1) := by
    rw [Measure.real, Measure.real, addHaar_ball_of_pos ν _ zero_lt_two,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ Module.finrank ℝ X)]
  have hfin : ν (A '' ball (0 : X) 2) ≠ ⊤ := by
    rw [addHaar_image_linearMap]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have h₁' := measureReal_mono (μ := ν) h₁ hfin
  have h₂' := measureReal_mono (μ := ν) h₂ measure_ball_lt_top.ne
  rw [ha, hb] at h₁' h₂'
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    rw [one_mul, mul_comm _ |L.det|, mul_assoc]
    exact h₁'
  · exact le_of_mul_le_mul_right h₂' hpos

theorem Interpolation.jacobian {U : Set X} {f g : X → X}
    {A B : X → X →L[ℝ] X} {H t : ℝ}
    (P : Interpolation U f g A B H) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ U, 1 ≤ (2 : ℝ) ^ Module.finrank ℝ X * |(lineDeriv A B t x).det| :=
  fun _ hx => (det_near_id ν (P.derivative_id ht hx)).1

end UniqueCFT.Probe
end
