module

public import UniqueCFT.Entropy.SweepCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The opposite quarter sweeps have a quantitative separation. A pair
of concentric disks with radii 17r and 69r/4 separates them, so a single
type of disk exterior estimate suffices for closing the circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Metric
variable {r a b : ℝ} {z : ℂ}

private theorem projection_bound (z : ℂ) :
    |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have hr : 0 ≤ 3 / 2 * ‖z‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  rw [← sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr,
    mul_pow, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (|z.re| - |z.im|),sq_abs z.re,sq_abs z.im]

private theorem project (x : ℂ) (ha : |a| = 1) (hb : |b| = 1) :
    a * x.re + b * x.im ≤ 3 / 2 * ‖x‖ := by
  have h := add_le_add (le_abs_self (a * x.re)) (le_abs_self (b * x.im))
  rw [abs_mul, abs_mul, ha, hb, one_mul, one_mul] at h
  exact h.trans (projection_bound x)

theorem swept_quarter_projection (ha : |a| = 1) (hb : |b| = 1)
    (hz : z ∈ swept r (quarter r a b)) : r / 2 < a * z.re + b * z.im := by
  obtain ⟨x,⟨hx,h₁,h₂⟩,hd⟩ := mem_swept.mp hz
  have hu := Complex.norm_le_abs_re_add_abs_im x
  rw [hx, ← one_mul |x.re|, ← ha, ← abs_mul, abs_of_nonneg h₁,
    ← one_mul |x.im|, ← hb, ← abs_mul, abs_of_nonneg h₂] at hu
  have hv := project (x-z) ha hb
  rw [Complex.sub_re, Complex.sub_im, ← dist_eq_norm, dist_comm] at hv
  linarith

theorem swept_quarter_disjoint (hr : 0 < r) (ha : |a| = 1) (hb : |b| = 1) :
    Disjoint (swept r (quarter r a b)) (swept r (quarter r (-a) (-b))) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h₁ := swept_quarter_projection ha hb hz
  have h₂ := swept_quarter_projection (by rwa [abs_neg]) (by rwa [abs_neg]) hz'
  linarith

theorem shortTube_disjoint (hr : 0 < r) : Disjoint (shortTube r 1) (shortTube r (-1)) :=
  swept_quarter_disjoint hr abs_one abs_one

theorem longTube_inter (hr : 0 < r) :
    longTube r 1 ∩ longTube r (-1) = shortTube r 1 ∪ shortTube r (-1) := by
  have hd : Disjoint (swept r (quarter r (-1) 1)) (swept r (quarter r 1 (-1))) := by
    simpa only [neg_neg] using swept_quarter_disjoint hr (show |(-1 : ℝ)| = 1 by norm_num) abs_one
  ext z
  have hn : z ∈ swept r (quarter r (-1) 1) → z ∉ swept r (quarter r 1 (-1)) :=
    fun hz => Set.disjoint_left.mp hd hz
  simp only [longTube, shortTube, arc, neg_neg, swept_union, mem_union, mem_inter_iff]
  tauto

theorem shortTube_norm_lt (hz : z ∈ shortTube r a) : ‖z‖ < 3*r := by
  obtain ⟨x,hx,hd⟩ := mem_swept.mp hz
  have h := dist_triangle z x 0
  rw [dist_zero_right,dist_zero_right,hx.1] at h
  linarith

/-- A common center for an inner disk covering the positive short tube
and an outer disk missing the negative short tube. -/
def separationCenter (r : ℝ) : ℂ := Complex.mk (12*r) (12*r)

private theorem dist_center_sq (r : ℝ) (z : ℂ) :
    dist z (separationCenter r) ^ 2 = ‖z‖ ^ 2 + 288 * r^2 - 24 * r * (z.re + z.im) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [separationCenter]
  ring

theorem shortTube_subset_ball (hr : 0 < r) :
    shortTube r 1 ⊆ ball (separationCenter r) (17*r) := by
  intro z hz
  have h₁ := swept_quarter_projection abs_one abs_one hz
  rw [one_mul, one_mul] at h₁
  have h₂ := (sq_lt_sq₀ (norm_nonneg z) (show 0 ≤ 3*r by linarith)).mpr (shortTube_norm_lt hz)
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg (show 0 ≤ 17*r by linarith), dist_center_sq]
  linarith only [h₂, mul_lt_mul_of_pos_left h₁ hr, sq_nonneg r]

theorem shortTube_outside_ball (hr : 0 < r) :
    shortTube r (-1) ⊆ (ball (separationCenter r) (69*r/4))ᶜ := by
  intro z hz
  have h₁ := swept_quarter_projection (show |(-1 : ℝ)| = 1 by norm_num)
    (show |(-1 : ℝ)| = 1 by norm_num) hz
  rw [mem_compl_iff, mem_ball, not_lt, ← sq_le_sq₀ (show 0 ≤ 69*r/4 by linarith)
    dist_nonneg, dist_center_sq]
  linarith only [mul_lt_mul_of_pos_left h₁ hr, sq_nonneg r, sq_nonneg ‖z‖]

end UniqueCFT.Entropy.Sweep
end
