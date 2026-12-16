module

public import UniqueCFT.Entropy.Loop.Actual
public import UniqueCFT.Geometry.LoopIncrement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Absolute continuity of the real angular entropy. A swept shell is
contained in the difference of two disks at the initial endpoint.
The estimate uses only the single-site increment bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Geometry Set Metric MeasureTheory Real

variable {d r a b R M : ℝ} {S : Finset Site → ℝ}

theorem orbit_dist (hd : 0 < d) (hab : a ≤ b) :
    dist (orbit d a) (orbit d b) ≤ d * (b - a) := by
  have hb := sub_nonneg.mpr hab
  have hs := abs_sin_le_abs (x := (b - a) / 2)
  rw [abs_of_nonneg (div_nonneg hb (by norm_num))] at hs
  have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at ht
  have he := cos_two_mul_eq_one_sub ((b - a) / 2)
  rw [show 2 * ((b - a) / 2) = b - a by ring] at he
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hd.le hb), chord_sq hd, he]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg d)]

/-- Every newly swept point lies in the shell at the old cap center. -/
theorem shell_subset (hd : 0 < d) (ha : 0 ≤ a) :
    region d r 0 b \ region d r 0 a ⊆
      ball (orbit d a) (r + d * (b-a)) \ ball (orbit d a) r := by
  rintro z ⟨hz, hn⟩
  obtain ⟨θ, hθ, ht⟩ := mem.mp hz
  have h : a ≤ θ := le_of_not_gt fun hlt => hn (mem.mpr ⟨θ, ⟨hθ.1, hlt.le⟩, ht⟩)
  have he := (orbit_dist hd h).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hθ.2 a) hd.le)
  rw [dist_comm] at he
  exact ⟨(dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le ht he),
    fun hu => hn (mem.mpr ⟨a, ⟨ha, le_rfl⟩, hu⟩)⟩

theorem area_bound (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (region d r 0 b \ region d r 0 a) ≤
      π * (d * (b - a)) * (2 * r + d * (b - a)) := by
  have hp := mul_nonneg hd.le (sub_nonneg.mpr hab)
  have ht := window_ball (orbit d a) (r + d * (b - a))
  apply (measureReal_mono (shell_subset hd ha)
    (ht.sdiff (window_ball _ _)).bounded.measure_lt_top.ne).trans_eq
  rw [measureReal_sdiff (ball_subset_ball (le_add_of_nonneg_right hp)) measurableSet_ball
    ht.bounded.measure_lt_top.ne, area_ball _ (add_nonneg hr.le hp), area_ball _ hr.le]
  ring

theorem entropy_dist (hd : 0 < d) (hr : 0 < r) (hm : SiteBound S M)
    (ha : a ∈ Icc (3 * angleWidth) (4 * angleWidth))
    (hb : b ∈ Icc (3 * angleWidth) (4 * angleWidth)) (hab : a ≤ b) :
    dist (entropy S d r a) (entropy S d r b) ≤
      π * d * (2 * r + d * angleWidth) * M * dist a b := by
  have hi := (abs_nonneg _).trans (hm 0 ∅)
  have h₁ := average_abs_sub_le hm (window d r 0 b) (window d r 0 a)
  rw [sdiff_eq_empty.mpr (mono le_rfl hab), measureReal_empty, add_zero] at h₁
  rw [dist_comm, dist_comm a, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
  apply h₁.trans
  have h₂ := area_bound hd hr (by linarith [angleWidth_pos, ha.1] : 0 ≤ a) hab
  have h₃ := mul_le_mul_of_nonneg_left (show b - a ≤ angleWidth by linarith [ha.1, hb.2]) hd.le
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃)
    (mul_nonneg pi_pos.le (mul_nonneg hd.le (sub_nonneg.mpr hab))))
  exact (mul_le_mul_of_nonneg_right h₄ hi).trans_eq (by ring)

/-- The exact regularity condition used by the loop integral follows
for the actual averaged entropy on every fixed positive mesh. -/
theorem actual_regular (hm : SiteBound S M) (h : Gap (R + r) r) : (actual S h).Regular := by
  have hp := h.large
  have hr := h.pos
  have ha := angleWidth_pos
  have hs := (abs_nonneg _).trans (hm 0 ∅)
  have hk : 0 ≤ π * (R+r) * (2 * r + (R+r) * angleWidth) * M := by positivity
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨_, hk⟩)
  rw [uIcc_of_le (by linarith : 3 * angleWidth ≤ 4 * angleWidth)]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact entropy_dist hp hr hm hu hv huv
  · rw [dist_comm, dist_comm u]
    exact entropy_dist hp hr hm hv hu hvu

end UniqueCFT.Entropy.Sweep.ArcLoop
end
