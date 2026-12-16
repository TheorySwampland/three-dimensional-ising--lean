module

public import UniqueCFT.Selection.Inner.Crown.Log
public import UniqueCFT.Lattice.Inner.Polygon.RectangleEnvelope
public import UniqueCFT.Geometry.Crown.SweepScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the full time convolution from bounds on doubling
intervals. Moving the disk contact from depth N/(1000n) to radius N
costs at most a further linear factor in n. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open Real Set MeasureTheory Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep QFTModel.Ising3D
open UniqueCFT.Geometry.Crown

variable {n : ℕ} {α C : ℝ}

private theorem shift_depth (ν : CriticalState) (hα : 0 < α) (ha : α ≤ 1/8)
    (hn : 256 ≤ n) (t : ℝ) :
    smooth α (shiftedArm ν (1000*(n:ℝ))⁻¹) t ≤ 1000*n * armReading ν α 1 t := by
  have hl : 1 ≤ 1000*(n:ℝ) := by linarith only [cast_large hn]
  have hp := zero_lt_one.trans_le hl
  have hs : |log (1000*(n:ℝ))⁻¹| ≤ log (1000*(n:ℝ)) := by
    rw [log_inv,abs_neg,abs_of_nonneg (log_nonneg hl)]
  have he := (latticeSecant.weighted ν hα zero_lt_one t).shift_le hα
    (latticeSecant.measurable ν zero_le_one)
    (fun s => (latticeSecant.bounds ν zero_lt_one s).1) hs
  have hf : exp (α*log (1000*(n:ℝ))) ≤ 1000*(n:ℝ) :=
    (exp_le_exp.mpr (mul_le_of_le_one_left (log_nonneg hl)
      (by linarith only [ha] : α ≤ 1))).trans_eq (exp_log hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (unit_reading_nonneg ν hα t))
  simpa only [shiftedArm,armReading,smooth,add_right_comm t (log _)] using he

theorem time_seam (ν : CriticalState) (hα : 0 < α) (ha : α ≤ 1/8) (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 256 ≤ n → ∀ (Y : ℝ → ℝ), Measurable Y →
      (∀ r, 0 < r → 0 ≤ Y r) → (∀ N, 0 < N →
        IntegrableOn (fun r => Y r / r) (Icc N (2*N)) ∧
        (∫ r in Icc N (2*N), Y r / r) ≤
          C*(n:ℝ)^9*(1+excess (planeEntropy ν) (depth n N) (2*depth n N))) →
      ∀ t, Weighted α (fun s => Y (exp s)) t ∧
        smooth α (fun s => Y (exp s)) t ≤ K*(n:ℝ)^(10:ℝ)*(1+armReading ν α 1 t) := by
  have hL : 0 < log 2 := log_pos (by norm_num)
  let D := exp (α*log 2) / log 2
  have hD : 0 < D := div_pos (exp_pos _) hL
  refine ⟨D*C*2000,by positivity,?_⟩
  intro n hn Y hm hp hb t
  let w := (1000*(n:ℝ))⁻¹
  have hw : 0 < w := inv_pos.mpr (by linarith only [cast_large hn])
  have hi := (weighted_const hα 1 t).add ((shiftedArm_weighted ν hα w t).scale 2)
  have hj := hi.scale (C*(n:ℝ)^9)
  have hc := weighted_of_window_le hα hL (hm.comp measurable_exp) (fun s => hp _ (exp_pos s)) hj
  obtain ⟨hf,hf'⟩ := hc (by
    intro x
    obtain ⟨h₁,h₂⟩ := hb _ (exp_pos x)
    obtain ⟨h₃,h₄⟩ := log_window Y x h₁
    refine ⟨h₃,h₄.le.trans (h₂.trans ?_)⟩
    have he : depth n (exp x) = w * exp x := by rw [depth,div_eq_inv_mul]
    rw [he]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (excess_le_shiftedArm ν hw
      (by norm_num : (1:ℝ) ≤ 2) x)) (by positivity))
  refine ⟨hf,hf'.trans ?_⟩
  rw [smooth_scale,smooth_add (weighted_const hα 1 t) ((shiftedArm_weighted ν hα w t).scale 2),
    smooth_constant hα,smooth_scale]
  have ht : 1 + 2 * smooth α (shiftedArm ν w) t ≤ 2000*n * (1+armReading ν α 1 t) := by
    unfold w
    linarith only [shift_depth ν hα ha hn t,cast_large hn]
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C*(n:ℝ)^9 by positivity)) hD.le).trans_eq (by ring)

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
