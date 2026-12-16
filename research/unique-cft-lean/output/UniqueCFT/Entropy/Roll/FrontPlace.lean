module

public import UniqueCFT.Entropy.Roll.FrontFrame
public import UniqueCFT.Geometry.Roll.ForwardPath

/-! The finite arc coincides with a normalized forward sweep. The
terminal disk with excess radius fits in a second sweep, even at the
initial time when only a small part of the trajectory has been run. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Front

open Real Set Metric ArcLoop Geometry.Roll
open Geometry (planeReading planeReading_eq conditional)

variable {S : Finset Site → ℝ} {D ρ d a b s k κ x ψ : ℝ} {V : Set ℂ}

theorem placed_front (hr : 0 < ρ) (hd : D = ρ*d) (hp : 0 < d) (a s : ℝ) :
    region D ρ a s = place D ρ a (frontSweep d 0 (d*(s-a))) := by
  ext z
  rw [place_iff hr, mem]
  constructor
  · rintro ⟨θ,hθ,hz⟩
    refine ⟨d*(θ-a),⟨mul_nonneg hp.le (sub_nonneg.mpr hθ.1),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hθ.2 _) hp.le⟩,?_⟩
    rw [mul_div_cancel_left₀ _ hp.ne',neg_sub,zero_mul,add_zero]
    rw [tangent_dist hr hd a] at hz
    exact (mul_lt_mul_iff_right₀ hr).mp (hz.trans_eq (mul_one _).symm)
  · rintro ⟨u,hu,hz⟩
    have ht : u/d ≤ s-a := (div_le_iff₀' hp).mpr hu.2
    have hl : 0 ≤ u/d := div_nonneg hu.1 hp.le
    refine ⟨a+u/d,⟨by linarith,by linarith⟩,?_⟩
    rw [tangent_dist hr hd a,show a-(a+u/d) = -(u/d) by ring]
    rw [zero_mul,add_zero] at hz
    exact (mul_lt_mul_of_pos_left hz hr).trans_eq (mul_one _)

theorem body_in_front (hr : 0 < ρ) (hd : D = ρ*d) (hp : 0 < d) (hk : 0 ≤ k)
    (ha : a ≤ s) (ht : κ*(b-s) ≤ k*(s-a)) :
    body D ρ κ a b s ⊆ place D ρ a (frontSweep d k (d*(s-a))) := by
  intro z hz
  rw [place_iff hr]
  rcases hz with h|h
  · rw [placed_front hr hd hp,place_iff hr] at h
    obtain ⟨u,hu,hz⟩ := h
    rw [zero_mul,add_zero] at hz
    exact ⟨u,hu,hz.trans_le (le_add_of_nonneg_right (mul_nonneg hk hu.1))⟩
  · refine ⟨d*(s-a),⟨mul_nonneg hp.le (sub_nonneg.mpr ha),le_rfl⟩,?_⟩
    rw [mul_div_cancel_left₀ _ hp.ne',neg_sub]
    rw [mem_ball, tangent_dist hr hd a,radius] at h
    apply (mul_lt_mul_iff_right₀ hr).mp
    refine h.trans_le ?_
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hr.le hp.le)]

theorem window_frontSweep (hd : 0 < d) (hk : k ≤ 1) (b : ℝ) : Window (frontSweep d k b) := by
  refine ⟨(drift_open (fun u => Geometry.Roll.center d (-(u/d))) k b).measurableSet,?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨1+2*b,?_⟩
  rintro z ⟨u,hu,hz⟩
  have ht := dist_triangle z (Geometry.Roll.center d (-(u/d))) 0
  rw [dist_zero_right,dist_zero_right] at ht
  linarith only [ht,hz,center_le_arc hd hu.1,hu.2,mul_le_mul_of_nonneg_right hk hu.1]

theorem window_rear (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    Window (g x '' rear d ψ) :=
  ⟨(image_rear_open hd hx ψ).measurableSet,isBounded_closedBall.subset (image_rear_bound hd hx ψ)⟩

theorem placed_disjoint (hr : 0 < ρ) (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hb : k+b ≤ x/2) (D a : ℝ) :
    Disjoint (place D ρ a (frontSweep d k b)) (place D ρ a (g (-x) '' rear d ψ)) := by
  have hx' : x ∈ Ioo (0:ℝ) (1/8) := ⟨hx.1,by linarith [hx.2]⟩
  refine disjoint_left.mpr fun z hz hy => ?_
  rw [place_iff hr] at hz hy
  refine disjoint_left.mp (front_rear_disjoint hd hp hx' hk hb) ⟨hz,?_⟩ hy
  obtain ⟨u,hu,he⟩ := hy
  rw [← he,mem_closedBall_zero_iff,not_le]
  have hn : 1 < ‖u‖ := lt_of_not_ge (fun h => hu.2 (mem_closedBall_zero_iff.mpr h))
  exact (g_out (by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2] : |-x| < 1)
    (rear_den hd hx' (subset_closure hu))).mpr hn

theorem conditional_le (hs : Submodular S) {B A C P : Set ℂ}
    (ha : Window A) (hc : Window C) (hp : Window P)
    (hi : B ⊆ A) (he : A ⊆ C) (hd : Disjoint C P) :
    conditional (planeReading S) B A P ≤ conditional (planeReading S) B C P := by
  have h := reading_mono hs hp ha hc he (fun _ hz => (disjoint_left.mp hd hz.2 hz.1).elim)
  rw [conditional,conditional,union_eq_self_of_subset_left hi,
    union_eq_self_of_subset_left (hi.trans he),planeReading_eq ha,planeReading_eq hc,
    planeReading_eq (ha.union hp),planeReading_eq (hc.union hp)]
  unfold reading at h
  linarith only [h]

end UniqueCFT.Entropy.Sweep.Roll.Front
end
