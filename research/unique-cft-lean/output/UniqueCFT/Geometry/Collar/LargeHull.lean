module

public import UniqueCFT.Geometry.Collar.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial envelopes are filled across the original disk rim.
A strict contraction moves both the radial and transverse constraints
into their interiors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Bornology

variable {r t u ξ k : ℝ} {z : ℂ} {i : Bool}

theorem largeHull_open (r t u ξ : ℝ) : IsOpen (largeHull r t u ξ) :=
  (isOpen_ball.union (largeCap_open _ _ _ _ _)).union (largeCap_open _ _ _ _ _)

theorem largeCap_bounded (r t u ξ : ℝ) (i : Bool) : IsBounded (largeCap r t u ξ i) :=
  isBounded_ball.subset inter_subset_left

theorem largeHull_bounded (r t u ξ : ℝ) : IsBounded (largeHull r t u ξ) :=
  (isBounded_ball.union (largeCap_bounded _ _ _ _ _)).union (largeCap_bounded _ _ _ _ _)

theorem largeSide_smul (hk : 0 ≤ k) (t u : ℝ) (i : Bool) (z : ℂ) :
    largeSide t u i (k • z) = k * largeSide t u i z := by
  cases i <;> simp only [largeSide,across,Bool.false_eq_true,↓reduceIte,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hk] <;> ring

theorem large_disk_shrink (hr : 0 < r) (hk : k ∈ Ioo 0 (1:ℝ))
    (z : ℂ) (hz : z ∈ closure (ball (0:ℂ) r)) : k • z ∈ ball (0:ℂ) r := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
  have hh := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  rw [dist_zero_right] at hh
  exact (mul_le_mul_of_nonneg_left hh hk.1.le).trans_lt (mul_lt_of_lt_one_left hr hk.2)

theorem largeCap_shrink (hr : 0 < r) (hξ : 0 < ξ) (hk : k ∈ Ioo 0 (1:ℝ))
    (z : ℂ) (hz : z ∈ closure (largeCap r t u ξ i)) : k • z ∈ largeCap r t u ξ i := by
  have he : closure (largeCap r t u ξ i) ⊆ {w | 2*ξ*‖w‖ - ξ*r ≤ largeSide t u i w} :=
    closure_minimal (fun w h => (show 2*ξ*‖w‖ - ξ*r < largeSide t u i w from h.2).le) (isClosed_le (by fun_prop) (largeSide_continuous _ _ _))
  have ht : 2*ξ*‖z‖ - ξ*r ≤ largeSide t u i z := he hz
  refine ⟨large_disk_shrink (by linarith only [hr]) hk _ (closure_mono inter_subset_left hz),?_⟩
  change 2*ξ*‖k • z‖ - ξ*r < largeSide t u i (k • z)
  rw [largeSide_smul hk.1.le,norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
  linarith only [mul_le_mul_of_nonneg_left ht hk.1.le,mul_lt_of_lt_one_left (mul_pos hξ hr) hk.2]

theorem large_shrink (hr : 0 < r) (hξ : 0 < ξ) (hk : k ∈ Ioo 0 (1:ℝ))
    (z : ℂ) (hz : z ∈ closure (largeHull r t u ξ)) : k • z ∈ largeHull r t u ξ := by
  rw [largeHull,closure_union,closure_union] at hz
  rcases hz with (hz|hz)|hz
  · exact .inl (.inl (large_disk_shrink hr hk z hz))
  · exact .inl (.inr (largeCap_shrink hr hξ hk z hz))
  exact .inr (largeCap_shrink hr hξ hk z hz)

theorem large_axis (hr : 0 < r) (hξ : 0 < ξ) (hz : z ∈ largeHull r t u ξ)
    (he : across t u z = 0) : ‖z‖ < r := by
  have hh (i : Bool) : largeSide t u i z = 0 := by simp [largeSide,he]
  have hu (i : Bool) (hz : z ∈ largeCap r t u ξ i) : ‖z‖ < r := by
    apply lt_of_mul_lt_mul_left _ hξ.le
    linarith only [show 2*ξ*‖z‖ - ξ*r < largeSide t u i z from hz.2,hh i,mul_pos hξ hr]
  rcases hz with (hz|hz)|hz
  · simpa only [mem_ball,dist_zero_right] using hz
  · exact hu _ hz
  exact hu _ hz

end UniqueCFT.Geometry.Collar.Band
end
