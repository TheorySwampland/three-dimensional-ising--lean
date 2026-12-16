module

public import UniqueCFT.Geometry.Collar.Flip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both sides of a sufficiently thin annular cut fit into the moving
end disks of two opposite short arms after a single inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Complex Set Metric

def length (s r η : ℝ) := 64 / η * ((r-s)/r)

variable {s r t η c : ℝ} {z : ℂ}

namespace Thin

variable (h : Thin s r t η c)
include h

theorem length_pos : 0 < length s r η :=
  mul_pos (div_pos (by norm_num) h.width) (div_pos (sub_pos.mpr h.thick) h.pos)

theorem length_eq : length s r η * (η*r^2/8) = 8*r*(r-s) := by
  have hr := h.pos
  have he := h.width
  unfold length
  field_simp
  ring

theorem length_le : length s r η ≤ η/64 := by
  apply le_of_mul_le_mul_right _ (show 0 < η*r^2/8 from
    div_pos (mul_pos h.width (pow_pos h.pos _)) (by norm_num))
  rw [h.length_eq]
  linarith only [mul_le_mul_of_nonneg_left h.small h.pos.le]

theorem axial_gap {i : Bool} (hz : z ∈ wing s r t η i) :
    η*r^2/8 < if i then lateral r c z else -lateral r c z := by
  obtain ⟨hr,hs⟩ := mem_shell.mp hz.1
  have hn := h.inner.trans_le hs
  have hp : r^2/2 < (1+c^2)*r*‖z‖ := by
    have hl : r/2 < ‖z‖ := by linarith only [h.twice,hs]
    linarith only [mul_lt_mul_of_pos_left hl h.pos,
      mul_nonneg (sq_nonneg c) (mul_pos h.pos hn).le]
  rw [lateral_eq h.center hn]
  have hh := h.wing_dir hz
  have hk := mul_lt_mul_of_pos_left hp h.width
  have hm := mul_pos (mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg c)) h.pos) hn
  cases i
  · change dir z < t-η/2 at hh
    simp only [Bool.false_eq_true,ite_false]
    linarith only [hk,mul_lt_mul_of_pos_left hh hm,
      mul_nonneg h.shift.1.le (sq_nonneg (r-‖z‖)),mul_pos h.width (pow_pos h.pos 2)]
  change t+η/2 < dir z at hh
  have hx : c*(r-‖z‖)^2 < η*r^2/8 := by
    have ht := mul_lt_mul_of_pos_right (show 8*(r-‖z‖) < η*r by
      linarith only [hs,h.thick_le]) h.pos
    have hv := mul_lt_mul_of_pos_left (sub_lt_self r hn) (sub_pos.mpr hr)
    linarith only [ht,hv,mul_le_of_le_one_left (sq_nonneg (r-‖z‖)) h.shift.2.le]
  simp only [ite_true]
  linarith only [hk,hx,mul_lt_mul_of_pos_left hh hm]

theorem lateral_le {i : Bool} (hz : z ∈ wing s r t η i) :
    length s r η < if i then (flip r c z).re else -(flip r c z).re := by
  have hd := normSq_pos.mpr (h.shell_regular hz.1)
  have he : length s r η * normSq (z-c*r) < η*r^2/8 := by
    have hr := h.pos
    have hh := h.width
    linarith only [mul_lt_mul_of_pos_left (h.denominator hz.1) h.length_pos,
      mul_le_mul_of_nonneg_right h.length_le (sq_nonneg r),mul_pos hh (pow_pos hr 2)]
  have hu := (lt_div_iff₀ hd).mpr (he.trans (h.axial_gap hz))
  rw [flip_re]
  cases i
  · simp only [Bool.false_eq_true,ite_false,neg_div] at hu ⊢
    exact hu
  exact hu

theorem excess {i : Bool} (hz : z ∈ wing s r t η i) :
    Chart.height 1 (flip r c z) < length s r η *
      (if i then (flip r c z).re else -(flip r c z).re) := by
  obtain ⟨hr,hs⟩ := mem_shell.mp hz.1
  have hq : 0 < r^2-‖z‖^2 := sub_pos.mpr
    ((sq_lt_sq₀ (norm_nonneg _) h.pos.le).mpr hr)
  have hm := mul_lt_mul_of_pos_left (h.axial_gap hz) h.length_pos
  rw [h.length_eq] at hm
  have hu : (1-c^2)*(r^2-‖z‖^2) < length s r η *
      (if i then lateral r c z else -lateral r c z) := by
    apply lt_of_lt_of_le _ hm.le
    linarith only [mul_le_of_le_one_left hq.le (sub_le_self 1 (sq_nonneg c)),
      mul_le_mul_of_nonneg_left hs h.pos.le,sq_nonneg (r-‖z‖),
      mul_pos h.pos (sub_pos.mpr h.thick)]
  rw [flip_height (h.shell_regular hz.1),flip_re]
  have hd := normSq_pos.mpr (h.shell_regular hz.1)
  cases i
  · simp only [Bool.false_eq_true,ite_false,← neg_div,← mul_div_assoc] at hu ⊢
    exact (div_lt_div_iff_of_pos_right hd).mpr hu
  simp only [ite_true,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hd).mpr hu

theorem end_disk {i : Bool} (hz : z ∈ wing s r t η i) :
    ‖flip r c z - ((if i then length s r η else -length s r η : ℝ) : ℂ)‖ < 1 := by
  have hu := mul_lt_mul_of_pos_left (h.lateral_le hz) h.length_pos
  have he := h.excess hz
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,← normSq_eq_norm_sq]
  cases i <;> simp [Chart.height,normSq_apply] at he hu ⊢ <;> linarith only [he,hu]

end Thin
end UniqueCFT.Geometry.Collar.Band
end
