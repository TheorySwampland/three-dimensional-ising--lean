module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Apron
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict contraction in the lower disk frame. As long as the
contracted point remains outside that disk, its squared distance
to the tangency decreases by more than the radial factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve

def radial (z : ℂ) := z.re^2 + z.im^2

theorem radial_norm (z : ℂ) : radial z = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,radial,sq,sq]

theorem radial_continuous : Continuous radial := by unfold radial; fun_prop

def shrink (p : Track) (k : ℝ) (z : ℂ) := k • z - (k-1) • pole p.r

variable (p : Track) {z : ℂ} {k A B : ℝ}

theorem shrink_real (k : ℝ) (z : ℂ) : (p.shrink k z).re = k*z.re := by
  simp [shrink,pole]

theorem shrink_imag (k : ℝ) (z : ℂ) :
    (p.shrink k z).im = k*z.im - (1-k)*p.r := by
  simp only [shrink,Complex.sub_im,Complex.smul_im,smul_eq_mul,pole]
  ring

theorem shrink_dist (hk : 0 < k) (z : ℂ) :
    dist (p.shrink k z) (pole p.r) = k*dist z (pole p.r) := by
  rw [shrink,dist_eq_norm,sub_smul,one_smul,sub_sub,sub_add_cancel,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hk,← dist_eq_norm]

theorem radial_shrink (hk : 0 < k) (hu : k < 1) (hw : p.shrink k z ∉ disk p.r) :
    radial (p.shrink k z) < k*radial z := by
  have hh : p.r ≤ dist (p.shrink k z) (pole p.r) := le_of_not_gt fun h => hw h
  rw [p.shrink_dist hk] at hh
  have hd := pos_of_mul_pos_right (p.rad.trans_le hh) hk.le
  have h₁ := pow_le_pow_left₀ p.rad.le hh 2
  have h₂ := mul_lt_mul_of_pos_right hu (mul_pos hk (sq_pos_of_pos hd))
  have ht : p.r^2 < k * dist z (pole p.r)^2 := by linarith only [h₁,h₂]
  have he : radial (p.shrink k z) - k*radial z =
      (1-k)*(p.r^2 - k*dist z (pole p.r)^2) := by
    rw [radial,radial,p.shrink_real,p.shrink_imag]
    linear_combination k*(1-k) * pole_dist z p.r
  exact sub_neg.mp (he.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hu) (sub_neg.mpr ht)))

theorem shrink_above (hk : 0 < k) (hu : k < 1) (ha : 0 < A) (hb : 0 < B)
    (hz : 2*A*z.im ≤ B*radial z) (hy : (A+B*p.r)*z.im < A*p.r) :
    2*A*(p.shrink k z).im < B*radial (p.shrink k z) := by
  have hh : k*((A+B*p.r)*z.im) < A*p.r := by
    rcases le_or_gt 0 ((A+B*p.r)*z.im) with h|h
    · exact (mul_le_of_le_one_left h hu.le).trans_lt hy
    exact (mul_neg_of_pos_of_neg hk h).trans (mul_pos ha p.rad)
  rw [radial,p.shrink_real,p.shrink_imag]
  rw [radial] at hz
  linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg k),
    mul_lt_mul_of_pos_left hh (sub_pos.mpr hu),mul_nonneg hb.le (sq_nonneg ((1-k)*p.r))]

theorem shrink_apron (hk : 0 < k) (hu : k < 1) (hw : p.shrink k z ∉ disk p.r)
    (hz : z ∈ closure (apron p.s p.d)) : p.shrink k z ∈ apron p.s p.d := by
  have hs := p.rad.trans_le p.upper
  have h₁ : ‖z‖ ≤ p.d := by
    have hh := closure_ball_subset_closedBall ((closure_mono sdiff_subset) hz)
    rwa [mem_closedBall,dist_zero_right] at hh
  have he : 2*p.s*z.im ≤ 1*radial z := by
    apply closure_minimal _ (isClosed_le (continuous_const.mul Complex.continuous_im)
      (continuous_const.mul radial_continuous)) hz
    exact fun x hx => (p.apron_above hx).le.trans_eq (one_mul _).symm
  have hy : (p.s+1*p.r)*z.im < p.s*p.r := by
    have ht : z.im < p.r/2 := by
      linarith only [(Complex.im_le_norm z).trans h₁,p.local_width,p.width,p.rad]
    rw [one_mul]
    linarith only [mul_lt_mul_of_pos_left ht (add_pos hs p.rad),
      mul_le_mul_of_nonneg_right p.upper p.rad.le]
  have hb := p.shrink_above hk hu hs one_pos he hy
  refine ⟨?_,?_⟩
  · rw [mem_ball_zero_iff,←sq_lt_sq₀ (norm_nonneg _) p.depth.le,← radial_norm]
    exact (p.radial_shrink hk hu hw).trans_le
      ((mul_le_of_le_one_left (by rw [radial_norm]; exact sq_nonneg _) hu.le).trans
        ((radial_norm z).trans_le (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)))
  rw [mem_closedBall,not_le,← sq_lt_sq₀ hs.le dist_nonneg]
  rw [radial] at hb
  linarith only [hb,upper_sq (p.shrink k z) p.s]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
