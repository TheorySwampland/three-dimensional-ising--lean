module

public import UniqueCFT.Geometry.Roll.ExteriorAngle
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both margins for the rear wing hold at the same terminal angle.
For a disk at a positive angle use its transformed circle. At the
active disk, a point on the rear semicircle moves into the interior
of the swept region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric Filter
open scoped Topology

variable {d θ ψ x : ℝ} {z : ℂ}

theorem sweep_mono (d : ℝ) : Monotone (sweep d) := by
  rintro a b hab z ⟨θ,hθ,h⟩
  exact ⟨θ,⟨hθ.1,hθ.2.trans hab⟩,h⟩

theorem rear_mono (d : ℝ) : Monotone (rear d) :=
  fun _ _ hab _ hz => ⟨sweep_mono d hab hz.1,hz.2⟩

theorem contact_inside (hd : 0 < d) (hp : 0 < ψ)
    (hz : ‖z‖ ≤ 1) (hl : z.re < 0) : z ∈ sweep d ψ := by
  let F (u : ℝ) := z.re*cos u + (d-z.im)*sin u
  have ho : IsOpen {u | F u < 0} := isOpen_lt (by unfold F; fun_prop) continuous_const
  have hf : ∀ᶠ u in 𝓝[>] (0:ℝ), F u < 0 :=
    (ho.eventually_mem (show (0:ℝ) ∈ _ by simp [F,hl])).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 (min π (ψ/2)) :=
    Ioo_mem_nhdsGT (lt_min pi_pos (half_pos hp))
  obtain ⟨u,hu,ht⟩ := (he.and hf).exists
  have ha := sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le (min_le_left _ _))
  refine ⟨2*u,⟨by linarith only [hu.1],by linarith only [hu.2.trans_le (min_le_right _ _)]⟩,?_⟩
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one,dist_center_sq,sin_two_mul,cos_two_mul_eq_one_sub]
  have hm := mul_neg_of_pos_of_neg (mul_pos hd ha) ht
  unfold F at hm
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,hm]

theorem inverse_rear (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 (1/8)) :
    g (-x) '' closure (rear d ψ) ⊆ sweep d ψ := by
  rintro _ ⟨z,hz,rfl⟩
  have hd' : 0 < d := by linarith only [hd.1]
  have hn := rear_den hd hx hz
  obtain ⟨θ,hθ,ht⟩ := rear_witness hz
  rcases hθ.1.eq_or_lt with he|he
  · rw [← he,center_zero,dist_zero_right] at ht
    have hl := (rear_orientation hd' hp.2.le hz).resolve_right
      (fun hy => by linarith only [hy,hd.1,ht,le_abs_self z.im,Complex.abs_im_le_norm z])
    have ha : |(-x)| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
    exact contact_inside hd' hp.1 (le_of_not_gt fun h => ht.not_gt ((g_out ha hn).mp h))
      ((shift_left hx hl hn).trans_lt (neg_lt_zero.mpr hx.1))
  obtain ⟨φ,hφ,hv⟩ := inverse_disk hd' ⟨he,hθ.2.trans_lt hp.2⟩
    ⟨hx.1,by linarith only [hx.2]⟩ ht hn
  exact ⟨φ,⟨hφ.1.le,hφ.2.trans hθ.2⟩,hv⟩

theorem rear_image_compact (hd : d ∈ Icc (3/2) 3) (hx : x ∈ Ioo 0 (1/8)) (ψ : ℝ) :
    IsCompact (g (-x) '' closure (rear d ψ)) :=
  (compact_rear hd ψ).image_of_continuousOn
    (fun _ hz => (g_continuousAt (rear_den hd hx hz)).continuousWithinAt)

theorem rear_image_closure (hd : d ∈ Icc (3/2) 3) (hx : x ∈ Ioo 0 (1/8)) (ψ : ℝ) :
    closure (g (-x) '' rear d ψ) = g (-x) '' closure (rear d ψ) := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (rear_image_compact hd hx ψ).isClosed) ?_
  rintro _ ⟨z,hz,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp (g_continuousAt (rear_den hd hx hz)) ε he
  obtain ⟨y,hy,ht⟩ := Metric.mem_closure_iff.mp hz δ hδ
  exact ⟨g (-x) y,mem_image_of_mem _ hy,(dist_comm _ _).trans_lt (hs (by rwa [dist_comm]))⟩

theorem rear_within (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 (1/8)) :
    closure (g (-x) '' rear d ψ) ⊆ sweep d ψ := by
  rw [rear_image_closure hd hx]
  exact inverse_rear hd hp hx

theorem rear_margin (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 (1/8)) :
    ∃ ε : ℝ, 0 < ε ∧ cthickening ε (closure (g (-x) '' rear d ψ)) ⊆ sweep d ψ := by
  rw [rear_image_closure hd hx]
  exact (rear_image_compact hd hx ψ).exists_cthickening_subset_open (open_sweep _ _)
    (inverse_rear hd hp hx)

theorem rear_cover (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 (1/8)) :
    ∃ ε : ℝ, 0 < ε ∧ cthickening ε (closure (rear d ψ)) \ closedBall 0 1 ⊆
      g x '' rear d ψ := by
  let U := {y : ℂ | (1+(-x:ℝ)*y : ℂ) ≠ 0} ∩ (g (-x)) ⁻¹' sweep d ψ
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem ((isOpen_ne_fun (show Continuous (fun z : ℂ => 1+(-x:ℝ)*z)
      by fun_prop) continuous_const).mem_nhds hy.1)
      ((g_continuousAt hy.1).preimage_mem_nhds ((open_sweep _ _).mem_nhds hy.2))
  have hi : closure (rear d ψ) ⊆ U :=
    fun y hy => ⟨rear_den hd hx hy,inverse_rear hd hp hx (mem_image_of_mem _ hy)⟩
  obtain ⟨ε,he,hs⟩ := (compact_rear hd ψ).exists_cthickening_subset_open hU hi
  refine ⟨ε,he,?_⟩
  rintro y ⟨hy,hn⟩
  have ha : |(-x)| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
  have ht := hs hy
  exact ⟨g (-x) y,⟨ht.2,
    fun h => ((g_out ha ht.1).mpr (lt_of_not_ge (fun h' => hn (mem_closedBall_zero_iff.mpr h')))).not_ge
      (mem_closedBall_zero_iff.mp h)⟩,by simpa only [neg_neg] using g_inv ha ht.1⟩

end UniqueCFT.Geometry.Roll
end
