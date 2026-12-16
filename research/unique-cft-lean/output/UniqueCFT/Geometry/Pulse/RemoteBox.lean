module

public import UniqueCFT.Geometry.Pulse.RailTail
public import UniqueCFT.Geometry.Pulse.RailPair
public import UniqueCFT.Geometry.Pulse.SliceRegion
public import UniqueCFT.Geometry.Pulse.Tilt
public import UniqueCFT.Geometry.Pulse.LineBox
import Mathlib.Tactic.Linarith

/-!
# Rectangular localization of a truncated rail

Outside a disk, all points on the horizontal plane away from the line
of the cut belong either to the inward wedge or to the remote tail.
After translating one null coordinate, the same exterior together
with the inward wedge covers the complement of a bounded rectangle
at positive distance from the other null plane.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Wedge Metric

variable {a L R : ℝ}

theorem Rails.far_horizontal (s : Rails a L) (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → z.im ≠ a →
      plane z ∈ s.lowerInterior ∪ remote a n := by
  obtain ⟨M,hM⟩ := s.bounded_k
  have hm := (abs_nonneg _).trans (hM 0)
  have ha := s.pos
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨2*n + L + 4*(a+M) + 1,by linarith [s.length],fun z hz he => ?_⟩
  have hfar := hz.trans (Complex.norm_le_abs_re_add_abs_im z)
  rcases he.lt_or_gt with h | h
  · left
    refine mem_opposite_of_spacelike s.k_cont s.k_out (sub_neg.mpr h) (fun x => ?_)
    simp only [shiftRail,plane,spacelike,sub_zero]
    have hq := sub_neg.mpr h
    by_cases hx : x ∈ Ioo 0 L
    · have hk := (abs_le.mp (hM x)).1
      by_cases hy : z.im < -M
      · exact add_pos_of_pos_of_nonneg
          (mul_pos_of_neg_of_neg hq (sub_neg.mpr (hy.trans_le hk))) (sq_nonneg _)
      have hv : |z.im| ≤ a + M := abs_le.mpr ⟨by linarith, by linarith⟩
      have hd : a + M < |z.re-x| := by
        have ht := abs_sub_le z.re x 0
        rw [sub_zero,sub_zero,abs_of_pos hx.1] at ht
        linarith only [ht,hx.2,hfar,hv,hn,ha,hm]
      have hw := (sq_lt_sq₀ (by linarith : 0 ≤ a+M) (abs_nonneg _)).mpr hd
      rw [sq_abs] at hw
      have hu := mul_le_mul_of_nonneg_left (show z.im - s.k x ≤ a+M by linarith)
        (show 0 ≤ a - z.im by linarith)
      have hl := mul_le_mul_of_nonneg_right (show a - z.im ≤ a+M by linarith)
        (show 0 ≤ a+M by linarith)
      linarith only [hw,hu,hl]
    rw [s.k_out _ hx]
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hq hq) (sq_nonneg _)
  right
  change z ∈ plane ⁻¹' develop (remoteWindow a n)
  rw [plane_develop]
  refine ⟨h,?_⟩
  rw [abs_of_pos (ha.trans h)] at hfar
  by_cases hh : (n : ℝ) < |z.re|
  · exact Or.inl hh
  exact Or.inr (by linarith [s.length])

private theorem vertical_far (z : ℂ) (c : ℝ) (h : R + |c| < ‖z‖) :
    tilt one_pos c (plane z) ∈ develop (closedBall (0 : ℂ) R)ᶜ := by
  let p := tilt one_pos c (plane z)
  have hz : z ∈ shadow p := by
    simpa [otherFoot,p,tilt_apply,plane] using otherFoot_mem p
  have ht : |time p| = |c| / 2 := by
    simp [time,p,tilt_apply,plane,abs_div]
  change shadow p ⊆ _
  intro w hw he
  rw [shadow,mem_closedBall,ht] at hz hw
  rw [mem_closedBall,dist_zero_right] at he
  have hs := dist_triangle_right z w (position p)
  rw [dist_eq_norm z w] at hs
  linarith only [hs,hz,hw,he,h,norm_le_norm_sub_add z w]

theorem Rails.remote_box (s : Rails a L) (hR : 0 < R) :
    ∃ x y ℓ t c : ℝ, 0 < y ∧ 0 < ℓ ∧ 0 < t ∧
      ∀ z ∈ (closure (lineBox x y ℓ t))ᶜ, tilt one_pos c (plane z) ∈
        s.lowerInterior ∪ develop (closedBall (0 : ℂ) R)ᶜ := by
  obtain ⟨M,hM⟩ := s.bounded_k
  let c := -M-a
  let W := R + |c| + 1
  have hw : 0 < W := by unfold W; linarith [abs_nonneg c]
  have ha := s.pos
  refine ⟨-W,a/2,2*W,2*W,c,by linarith, by linarith, by linarith, fun z hz => ?_⟩
  by_cases h : a / 2 < z.im
  · right
    apply vertical_far
    by_contra! he
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    exact hz (subset_closure ⟨by unfold W; linarith, by unfold W; linarith, h,
      by unfold W; linarith⟩)
  left
  refine mem_opposite_of_spacelike s.k_cont s.k_out ?_ (fun x => ?_)
  · simp only [shiftRail,tilt_apply,one_mul,plane]
    linarith
  simp only [shiftRail,tilt_apply,one_mul,div_one,plane,spacelike,sub_zero]
  exact add_pos_of_pos_of_nonneg
    (mul_pos_of_neg_of_neg (by linarith) (by unfold c; linarith [(abs_le.mp (hM x)).1]))
    (sq_nonneg _)

end UniqueCFT.Geometry.Pulse
end
