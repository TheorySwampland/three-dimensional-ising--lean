module

public import UniqueCFT.Lattice.Report.Response.Block.Unit
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.Ring

/-! The true magnetic window has bounded second moment uniformly in
the fine width. An error in a multiplicative gain therefore costs only
its relative error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing Filter
open QFTModel.Ising3D (NormalizationTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {p : NormalizationTest} {s n : ℕ} {r B D : ℝ} {f : RealTest}

theorem field_second (h : WindowBound ν B) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    (∫ σ, (field ν (s*n) f σ)^2 ∂ν.val.toMeasure) ≤ B * (supBound f)^2 := by
  have hp := arm_pos ν (s*n)
  have hu := h _ (Nat.mul_pos hs hn) _ (panel_subset s hn)
    (supBound f) (apply_nonneg _ _) (weight (s*n) f) (fun x _ => weight_le _ _ x)
  simp_rw [field_eq ν hs hn hr hf]
  simp only [mul_pow, integral_const_mul, inv_pow]
  rw [inv_mul_le_iff₀ (by positivity), arm_sq]
  exact hu.trans_eq (by ring)

theorem target_field (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest)
    (σ : SpinConfiguration) :
    target ν p n f σ = arm ν n / unit ν p n * field ν n f σ := by
  rw [field, div_eq_mul_inv, mul_comm (arm ν n), mul_assoc,
    mul_inv_cancel_left₀ (arm_pos ν n).ne']
  rfl

theorem target_local (ν : CriticalState) (p : NormalizationTest) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    SpinLocal (panel s n) (target ν p (s*n) f) := by
  intro σ τ h
  rw [target_field, target_field, field_local ν hs hn hr hf σ τ h]

theorem target_second (h : WindowBound ν B) (hb : 0 < B)
    (hu : 0 < unit ν p (s*n)) (hv : (arm ν (s*n))^2 ≤ D * (unit ν p (s*n))^2)
    (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    (∫ σ, (target ν p (s*n) f σ)^2 ∂ν.val.toMeasure) ≤ D * (B * (supBound f)^2) := by
  simp_rw [target_field, mul_pow, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (field_second h hs hn hr hf) (sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (by rwa [div_pow, div_le_iff₀ (by positivity)]) (by positivity)

theorem target_bound (ν : CriticalState) (p : NormalizationTest) (hr : r < 1/2)
    (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (∫ σ, |target ν p (s*n) f σ| ∂ν.val.toMeasure) ≤ B := by
  obtain ⟨D,hd,hu⟩ := unit_bound ν p
  obtain ⟨B,hb,hw⟩ := exists_window_bound ν
  refine ⟨Real.sqrt (D * (B * (supBound f)^2)),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0,eventual_margin hr] with n h hn hm s hs
  obtain ⟨hp,hq⟩ := h s hs
  apply Observation.integral_abs_le_of_sq ((target_local ν p hs hn hm hf).memLp_two ν.val)
    (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact target_second hw hb hp hq hs hn hm hf

end UniqueCFT.Report.Response.Block
end
