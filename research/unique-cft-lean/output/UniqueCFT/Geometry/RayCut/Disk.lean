module

public import UniqueCFT.Geometry.Pulse.DevelopPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The swept disk in null coordinates. Its section at time zero is an
ordinary open ball, and its full development is the double cone given
by two quadratic inequalities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Metric Wedge Pulse Set

variable {R r : ℝ} {z : ℂ} {p : Point}

theorem plane_disk (hR : 0 < R) : plane ⁻¹' disk R = ball (0 : ℂ) R := by
  ext z
  rw [mem_preimage, plane_mem_disk, width, Real.lt_sqrt (abs_nonneg _), sq_abs,
    mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
    Complex.sq_norm, Complex.normSq_apply]
  constructor
  · intro h
    nlinarith only [h.2]
  · intro h
    exact ⟨(Complex.abs_im_le_norm z).trans_lt
      ((sq_lt_sq₀ (norm_nonneg _) hR.le).mp (by rwa [Complex.sq_norm, Complex.normSq_apply])),
      by nlinarith only [h]⟩

private theorem shadow_ball (hr : 0 ≤ r) :
    closedBall z r ⊆ ball (0 : ℂ) R ↔ ‖z‖ + r < R := by
  constructor
  · intro h
    by_cases hz : z = 0
    · subst z
      have hm : (r : ℂ) ∈ closedBall (0 : ℂ) r := by
        simp [mem_closedBall, abs_of_nonneg hr]
      simpa [mem_ball, abs_of_nonneg hr] using h hm
    have hp := norm_pos_iff.mpr hz
    let w := (1 + r / ‖z‖) • z
    have hw : w ∈ closedBall z r := by
      rw [mem_closedBall, dist_eq_norm]
      unfold w
      rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
    have he := mem_ball.mp (h hw)
    rw [dist_zero_right] at he
    unfold w at he
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      add_mul, one_mul, div_mul_cancel₀ _ hp.ne'] at he
  · intro h
    exact closedBall_subset_ball' (by rwa [dist_zero_right, add_comm])

theorem mem_disk_norm (hR : 0 < R) :
    p ∈ disk R ↔ ‖position p‖ + |time p| < R := by
  conv_lhs => rw [← develop_disk R, plane_disk hR]
  exact shadow_ball (abs_nonneg _)

private theorem disk_plus :
    (R + time p) ^ 2 - ‖position p‖ ^ 2 =
      (R + p.2.2) * (R - p.1) - p.2.1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [time, position]
  ring

private theorem disk_minus :
    (R - time p) ^ 2 - ‖position p‖ ^ 2 =
      (R - p.2.2) * (R + p.1) - p.2.1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [time, position]
  ring

/-- Both null faces of the open double cone. -/
theorem mem_disk (hR : 0 < R) :
    p ∈ disk R ↔ |p.2.2| < R ∧ p.2.1 ^ 2 < (R - p.1) * (R + p.2.2) ∧
      p.2.1 ^ 2 < (R + p.1) * (R - p.2.2) := by
  constructor
  · intro hp
    have hv := (mem_disk_iff.mp hp).1
    have he := (mem_disk_norm hR).mp hp
    have h₁ : ‖position p‖ < R + time p := by linarith [neg_le_abs (time p)]
    have h₂ : ‖position p‖ < R - time p := by linarith [le_abs_self (time p)]
    refine ⟨hv, ?_, ?_⟩
    · nlinarith only [disk_plus (R := R) (p := p), pow_lt_pow_left₀ h₁ (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)]
    · nlinarith only [disk_minus (R := R) (p := p), pow_lt_pow_left₀ h₂ (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)]
  · rintro ⟨hv, h₁, h₂⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp hv
    have hp : 0 < R - p.1 := pos_of_mul_pos_left
      ((sq_nonneg _).trans_lt h₁) (by linarith)
    have hq : 0 < R + p.1 := pos_of_mul_pos_left
      ((sq_nonneg _).trans_lt h₂) (by linarith)
    have h₃ : ‖position p‖ < R + time p := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by unfold time; linarith : 0 ≤ R + time p)]
      nlinarith only [h₁, disk_plus (R := R) (p := p)]
    have h₄ : ‖position p‖ < R - time p := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by unfold time; linarith : 0 ≤ R - time p)]
      nlinarith only [h₂, disk_minus (R := R) (p := p)]
    rw [mem_disk_norm hR, add_comm, ← lt_sub_iff_add_lt, abs_lt]
    constructor <;> linarith

end UniqueCFT.Geometry.RayCut
end
