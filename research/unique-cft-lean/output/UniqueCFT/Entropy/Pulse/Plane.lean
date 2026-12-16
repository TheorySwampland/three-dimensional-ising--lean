module

public import UniqueCFT.Geometry.Pulse.Plane
public import UniqueCFT.Entropy.Contact.Path
import Mathlib.Tactic.Linarith

/-!
Straight sweeps in the moving-frame geometry have exactly the open
horizontal windows used for the plane information. The central boundary
belongs to neither open arm. All equalities hold pointwise.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Sweep Metric Set

variable {R L : ℝ} {z : ℂ}

theorem plane_disk (R : ℝ) : plane ⁻¹' disk R = ball (0 : ℂ) R := by
  have e : tube R 0 0 = ball (0 : ℂ) R := by simpa using tube_singleton R 0
  rw [← e]
  ext z
  rw [mem_preimage, plane_mem_disk, mem_tube, abs_lt]
  simp only [width, chord, zero_sub, zero_add, abs_lt]

private theorem mem_closedDisk (hz : |z.im| < R) :
    z ∈ closedBall 0 R ↔ |z.re| ≤ width R z.im := by
  have hr := (abs_nonneg _).trans hz.le
  have hsq : 0 ≤ R ^ 2 - z.im ^ 2 :=
    sub_nonneg.mpr (sq_lt_sq' (abs_lt.mp hz).1 (abs_lt.mp hz).2).le
  rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr,
    Complex.sq_norm, Complex.normSq_apply, width, Real.le_sqrt (abs_nonneg _) hsq, sq_abs]
  constructor <;> intro h <;> linarith

theorem plane_leftArm (R L : ℝ) : plane ⁻¹' arm R L false 0 0 = leftArm R L := by
  ext z
  rw [mem_preimage, plane_mem_arm, orient_false, leftArm, openWing, mem_sdiff, mem_tube]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ -L - width R z.im < z.re ∧ z.re < 0 + width R z.im) ∧ _
  constructor
  · rintro ⟨hy, hl, hr⟩
    have hn : 0 ≤ width R z.im := Real.sqrt_nonneg _
    refine ⟨⟨hy, by linarith, by linarith⟩, ?_⟩
    rw [mem_closedDisk hy, abs_le]
    exact fun h => by linarith only [h.1, hl]
  · rintro ⟨⟨hy, hl, hr⟩, hn⟩
    refine ⟨hy, ?_, by linarith⟩
    by_contra! h
    exact hn ((mem_closedDisk hy).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

theorem plane_rightArm (R L : ℝ) : plane ⁻¹' arm R L true 0 0 = rightArm R L := by
  ext z
  rw [mem_preimage, plane_mem_arm, orient_true, rightArm, openWing, mem_sdiff, mem_tube]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ 0 - width R z.im < z.re ∧ z.re < L + width R z.im) ∧ _
  constructor
  · rintro ⟨hy, hl, hr⟩
    have hn : 0 ≤ width R z.im := Real.sqrt_nonneg _
    refine ⟨⟨hy, by linarith, by linarith⟩, ?_⟩
    rw [mem_closedDisk hy, abs_le]
    exact fun h => by linarith only [h.2, hl]
  · rintro ⟨⟨hy, hl, hr⟩, hn⟩
    refine ⟨hy, ?_, by linarith⟩
    by_contra! h
    exact hn ((mem_closedDisk hy).mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

theorem plane_mem_move (x : ℝ) (T : Set Point) :
    plane z ∈ move x 0 0 '' T ↔ plane (z - (x : ℂ)) ∈ T := by
  have hs : move (-x) 0 0 (plane z) = plane (z - x) := by
    simp [move, plane, sub_eq_add_neg]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← hs, ← he]
    simpa only [neg_zero, mul_zero, zero_mul, sub_zero] using
      (show move (-x) (-0) (2 * 0 * x - 0) (move x 0 0 p) ∈ T by
        rw [move_inv]; exact hp)
  · intro hm
    refine ⟨_, hm, ?_⟩
    rw [← hs, move_comp]
    simp [move_zero]

theorem plane_diskAt (R x : ℝ) : plane ⁻¹' (move x 0 0 '' disk R) = diskAt R x := by
  ext z
  rw [mem_preimage, plane_mem_move]
  change z - x ∈ plane ⁻¹' disk R ↔ _
  rw [plane_disk, diskAt, mem_ball, dist_zero_right, mem_ball, dist_eq_norm]

theorem plane_leftAt (R x L : ℝ) :
    plane ⁻¹' (move x 0 0 '' arm R L false 0 0) = leftAt R x L := by
  ext z
  rw [mem_preimage, plane_mem_move]
  change z - x ∈ plane ⁻¹' arm R L false 0 0 ↔ _
  rw [plane_leftArm, leftArm, openWing, leftAt]
  simp only [mem_sdiff, mem_tube, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.sub_re, Complex.ofReal_re, mem_closedBall, dist_eq_norm]
  exact and_congr (and_congr_right fun _ =>
    and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)) Iff.rfl

theorem plane_rightAt (R x L : ℝ) :
    plane ⁻¹' (move x 0 0 '' arm R L true 0 0) = rightAt R x L := by
  ext z
  rw [mem_preimage, plane_mem_move]
  change z - x ∈ plane ⁻¹' arm R L true 0 0 ↔ _
  rw [plane_rightArm, rightArm, openWing, rightAt]
  simp only [mem_sdiff, mem_tube, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.sub_re, Complex.ofReal_re, mem_closedBall, dist_eq_norm]
  exact and_congr (and_congr_right fun _ =>
    and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)) Iff.rfl

end UniqueCFT.Entropy.Pulse
end
