module

public import UniqueCFT.Geometry.Roll.Exterior
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The straight shrinking sweep and the circular growing sweep in
units of the active disk. The parameter s is arclength on the orbit
of centers, so the discrepancy from straight motion is quadratic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

def linearSweep (κ h : ℝ) : Set ℂ :=
  {z | ∃ s ∈ Icc 0 h, dist z (s:ℂ) < 1-κ*s}

def frontSweep (d k h : ℝ) : Set ℂ :=
  {z | ∃ s ∈ Icc 0 h, dist z (center d (-(s/d))) < 1+k*s}

def linear (κ h : ℝ) : Set ℂ := linearSweep κ h \ closedBall 0 1

def front (d k h : ℝ) : Set ℂ := frontSweep d k h \ closedBall 0 1

variable {s d k h κ : ℝ}

theorem open_linear (κ h : ℝ) : IsOpen (linear κ h) := by
  have he : linearSweep κ h = ⋃ s ∈ Icc 0 h, ball (s:ℂ) (1-κ*s) := by
    ext z
    simp [linearSweep]
  rw [linear,he]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).sdiff isClosed_closedBall

theorem open_front (d k h : ℝ) : IsOpen (front d k h) := by
  have he : frontSweep d k h = ⋃ s ∈ Icc 0 h, ball (center d (-(s/d))) (1+k*s) := by
    ext z
    simp [frontSweep]
  rw [front,he]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).sdiff isClosed_closedBall

theorem center_le_arc (hd : 0 < d) (hs : 0 ≤ s) : ‖center d (-(s/d))‖ ≤ s := by
  rw [← sq_le_sq₀ (norm_nonneg _) hs, Complex.sq_norm,Complex.normSq_apply]
  simp only [center,sin_neg,cos_neg]
  have hc := one_sub_sq_div_two_le_cos (x := s/d)
  have he : d^2 * (s/d)^2 = s^2 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg d),he,
    congrArg (fun y => d^2*y) (sin_sq_add_cos_sq (s/d))]

theorem center_linear (hd : 1 ≤ d) (hs : 0 ≤ s) (hu : s ≤ 1) :
    ‖center d (-(s/d)) - (s:ℂ)‖ ≤ s^2 := by
  have hd' := zero_lt_one.trans_le hd
  let y := s/d
  have hy : 0 ≤ y := div_nonneg hs hd'.le
  have hy' : y ≤ s := div_le_self hs hd
  have he : d*y = s := mul_div_cancel₀ _ hd'.ne'
  have hc : |1-cos y| ≤ y^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one y))]
    linarith only [one_sub_sq_div_two_le_cos (x := y)]
  have hb := abs_sub_sin_le y
  rw [abs_of_nonneg hy] at hb
  have hk : |sin y-y| + |1-cos y| ≤ y^2 := by
    rw [abs_sub_comm]
    linarith only [hb,hc,mul_le_mul_of_nonneg_left (hy'.trans hu) (sq_nonneg y),sq_nonneg y]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [center, Complex.sub_re, Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sin_neg,cos_neg, mul_neg, neg_neg, sub_zero]
  change |d*sin y-s| + |d*(1-cos y)| ≤ _
  rw [show d*sin y-s = d*(sin y-y) by rw [mul_sub,he],
    abs_mul,abs_mul,abs_of_pos hd',← mul_add]
  exact (mul_le_mul_of_nonneg_left hk hd'.le).trans (by
    rw [pow_two,← mul_assoc,he,pow_two]
    exact mul_le_mul_of_nonneg_left hy' hs)

theorem linear_ball (hκ : 0 ≤ κ) : linear κ h ⊆ ball 0 (1+h) := by
  rintro z ⟨⟨s,hs,hz⟩,_⟩
  refine (dist_triangle z (s:ℂ) 0).trans_lt ?_
  rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hs.1]
  linarith only [hz,hs.2,mul_nonneg hκ hs.1]

theorem front_ball (hd : 0 < d) (hk : k ≤ 1) : front d k h ⊆ ball 0 (1+2*h) := by
  rintro z ⟨⟨s,hs,hz⟩,_⟩
  refine (dist_triangle z (center d (-(s/d))) 0).trans_lt ?_
  rw [dist_zero_right]
  linarith only [hz,center_le_arc hd hs.1,hs.2,mul_le_mul_of_nonneg_right hk hs.1]

theorem front_mono (d k : ℝ) : Monotone (front d k) := by
  rintro h h' hh z ⟨⟨s,hs,hz⟩,he⟩
  exact ⟨⟨s,⟨hs.1,hs.2.trans hh⟩,hz⟩,he⟩

theorem front_growth (h : ℝ) {k' : ℝ} (hk : k ≤ k') : front d k h ⊆ front d k' h := by
  rintro z ⟨⟨s,hs,hz⟩,he⟩
  exact ⟨⟨s,hs,hz.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hk hs.1) _)⟩,he⟩

end UniqueCFT.Geometry.Roll
end
