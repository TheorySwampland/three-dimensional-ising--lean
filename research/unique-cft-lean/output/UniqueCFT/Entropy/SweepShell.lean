module

public import UniqueCFT.Entropy.SweepRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A thin annulus can be compared with two open disks tangent at a sampled
root. The unit lower bound on the distance between distinct lattice sites
makes this comparison uniform, including at simultaneous arrivals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Metric
variable {r t δ : ℝ} {x w : ℂ}

/-- Distinct sampled sites stay at least one unit apart. -/
theorem one_le_norm_embed {i : Site} (hi : i ≠ 0) : 1 ≤ ‖embed i‖ := by
  by_contra! h
  apply hi
  funext k
  have ha : |(i k : ℝ)| < 1 := by
    fin_cases k
    · simpa using (Complex.abs_re_le_norm (embed i)).trans_lt h
    · simpa using (Complex.abs_im_le_norm (embed i)).trans_lt h
  have hz : |i k| < 1 := by exact_mod_cast ha
  rw [abs_lt] at hz
  change i k = 0
  omega

theorem position_add (ω : Circle × ℂ) (i j : Site) :
    position ω (j + i) = rotation ω.1 (embed j) + position ω i := by
  simp only [position, map_add, add_assoc]

/-- A shell of half-thickness t around r, with a margin δ in the radii
of the two tangent disks. -/
structure Thin (r t δ : ℝ) : Prop where
  nonneg : 0 ≤ t
  le : t ≤ δ
  lt : δ < r
  room : (r + δ) * (4 * r * t) ≤ δ - t

theorem Thin.radius_pos (h : Thin r t δ) : 0 < r := h.nonneg.trans_lt (h.le.trans_lt h.lt)

theorem Thin.inner_pos (h : Thin r t δ) : 0 < r - t := sub_pos.mpr (h.le.trans_lt h.lt)

/-- Squared excess of the distance from the disk center over the radius. -/
private def residual (w : ℂ) (n : Circle) (s : ℝ) :=
  ‖w + (s : ℂ) * n‖ ^ 2 - s ^ 2

private theorem residual_eq (w : ℂ) (n : Circle) (s : ℝ) :
    residual w n s = ‖w‖ ^ 2 + s * (2 * (w.re * (n : ℂ).re + w.im * (n : ℂ).im)) := by
  have hn : (n : ℂ).re * (n : ℂ).re + (n : ℂ).im * (n : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  unfold residual
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  linarith only [congrArg (fun u => s ^ 2 * u) hn]

private theorem residual_compare (w : ℂ) (n : Circle) (s t : ℝ) :
    s * residual w n t = t * residual w n s - (t - s) * ‖w‖ ^ 2 := by
  rw [residual_eq, residual_eq]
  ring

private theorem residual_direction (x w : ℂ) :
    residual w (direction x) ‖x‖ = ‖w + x‖ ^ 2 - ‖x‖ ^ 2 := by
  rw [residual, norm_mul_direction]

/-- Every other lattice site in the smaller tangent disk is already in
the inner disk of the shell. -/
theorem Thin.inside (h : Thin r t δ) (hw : 1 ≤ ‖w‖)
    (hx : r - t ≤ ‖x‖) (hx' : ‖x‖ ≤ r + t)
    (hd : ‖w + ((r - δ : ℝ) : ℂ) * direction x‖ < r - δ) : ‖w + x‖ < r - t := by
  have hp := h.inner_pos.trans_le hx
  have hδ := sub_pos.mpr h.lt
  have hs : residual w (direction x) (r - δ) < 0 :=
    sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr hd)
  have ha : δ - t ≤ (‖x‖ - (r - δ)) * ‖w‖ ^ 2 :=
    (show δ - t ≤ ‖x‖ - (r - δ) by linarith).trans
      (le_mul_of_one_le_right (by linarith [h.le]) (one_le_pow₀ hw))
  have hb : (r - δ) * (‖x‖ ^ 2 - (r - t) ^ 2) ≤ δ - t := by
    have hc : ‖x‖ ^ 2 - (r - t) ^ 2 ≤ 4 * r * t := by
      linarith [(sq_le_sq₀ hp.le (hp.le.trans hx')).mpr hx']
    exact (mul_le_mul_of_nonneg_left hc hδ.le).trans
      ((mul_le_mul_of_nonneg_right (show r - δ ≤ r + δ by linarith [h.le,h.nonneg])
        (mul_nonneg (mul_nonneg (by norm_num) h.radius_pos.le) h.nonneg)).trans h.room)
  have he := residual_compare w (direction x) (r - δ) ‖x‖
  rw [residual_direction] at he
  rw [← sq_lt_sq₀ (norm_nonneg _) h.inner_pos.le]
  apply lt_of_mul_lt_mul_left _ hδ.le
  linarith only [ha, hb, he, mul_neg_of_pos_of_neg hp hs]

/-- Every other lattice site in the outer disk of the shell lies in the
larger tangent disk. The root itself is on the boundary and is excluded. -/
theorem Thin.outside (h : Thin r t δ) (hw : 1 ≤ ‖w‖)
    (hx : r - t ≤ ‖x‖) (hx' : ‖x‖ ≤ r + t)
    (hd : ‖w + x‖ < r + t) : ‖w + ((r + δ : ℝ) : ℂ) * direction x‖ < r + δ := by
  have hp := h.inner_pos.trans_le hx
  have hδ := add_pos_of_pos_of_nonneg h.radius_pos (h.nonneg.trans h.le)
  have hs : residual w (direction x) ‖x‖ < 4 * r * t := by
    rw [residual_direction]
    linarith [(sq_le_sq₀ h.inner_pos.le hp.le).mpr hx,
      (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hd.le)).mpr hd]
  have ha : δ - t ≤ (r + δ - ‖x‖) * ‖w‖ ^ 2 :=
    (show δ - t ≤ r + δ - ‖x‖ by linarith).trans
      (le_mul_of_one_le_right (by linarith [h.le]) (one_le_pow₀ hw))
  have he := residual_compare w (direction x) ‖x‖ (r + δ)
  have ht : residual w (direction x) (r + δ) < 0 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [ha, he, mul_lt_mul_of_pos_left hs hδ, h.room]
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (sub_neg.mp ht)

end UniqueCFT.Entropy.Sweep
end
