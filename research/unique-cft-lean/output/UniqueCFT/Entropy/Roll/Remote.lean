module

public import UniqueCFT.Entropy.Roll.Payment

/-! A remote thin annulus is tested at the positive real root.
Rotation covariance extends the same value to the entire circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real Metric
open MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r t η δ y c : ℝ} {z w : ℂ}

/-- Probe at distance at least c radii, in a shell of relative
thickness y. The disk portion is already conditioned on. -/
def remoteSet (y c : ℝ) (z : ℂ) :=
  ball (0:ℂ) ((1+y)*‖z‖) \ ball z (c*‖z‖)

def remoteLoss (S : Finset Site → ℝ) (y c r : ℝ) :=
  loss S (remoteSet y c (r:ℂ)) (r:ℂ)

def shadow (s r c : ℝ) (z : ℂ) := shell s r \ ball z (c*‖z‖)

theorem remote_probe (y c : ℝ) : Probe (remoteSet y c) := by
  refine ⟨fun _ => (window_ball _ _).sdiff (window_ball _ _), ?_⟩
  simp only [remoteSet, Set.mem_sdiff, mem_ball, dist_zero_right]
  exact (measurableSet_lt measurable_snd.norm (measurable_const.mul measurable_fst.norm)).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst)
      (measurable_const.mul measurable_fst.norm)).compl

theorem shadow_probe (s r c : ℝ) : Probe (shadow s r c) := by
  refine ⟨fun _ => (window_annulus _ _).sdiff (window_ball _ _), ?_⟩
  simp only [shadow, Set.mem_sdiff, mem_ball]
  exact (measurable_snd (window_annulus s r).measurable).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst)
      (measurable_const.mul measurable_fst.norm)).compl

theorem remote_measurable (S : Finset Site → ℝ) (y c : ℝ) :
    Measurable (remoteLoss S y c) :=
  ((remote_probe y c).measurable_loss S).comp Complex.measurable_ofReal

theorem remote_nonneg (h : Submodular S) (hc : 0 < c) (hr : 0 < r) (y : ℝ) :
    0 ≤ remoteLoss S y c r := by
  apply loss_nonneg h ((remote_probe y c).window _)
  intro hz
  apply hz.2
  exact mem_ball_self (mul_pos hc (by simpa [Complex.norm_real,abs_of_pos hr] using hr))

theorem remote_rotate (S : Finset Site → ℝ) (y c : ℝ) (z : ℂ) :
    loss S (remoteSet y c z) z = remoteLoss S y c ‖z‖ := by
  let q := direction z
  have hr : ‖(‖z‖:ℂ)‖ = ‖z‖ := by simp
  have hq : rotation q (‖z‖:ℂ) = z := by
    rw [rotation_apply, mul_comm, norm_mul_direction]
  rw [remoteLoss, loss, loss, ← integral_mul_left_eq_self _ q]
  apply integral_congr_ae
  filter_upwards with a
  have hd : sites (rootSample (q*a) z) (ball 0 ‖z‖) =
      sites (rootSample a (‖z‖:ℂ)) (ball 0 ‖z‖) := by
    have hx := rotated_disk q a (‖z‖:ℂ)
    rwa [hr,hq] at hx
  have hu : sites (rootSample (q*a) z) (remoteSet y c z) =
      sites (rootSample a (‖z‖:ℂ)) (remoteSet y c (‖z‖:ℂ)) := by
    ext j
    rw [mem_sites ((remote_probe y c).window _).bounded,
      mem_sites ((remote_probe y c).window _).bounded]
    let w := position (rootSample a (‖z‖:ℂ)) j
    have he : position (rootSample (q*a) z) j = rotation q w := by
      simpa only [hq] using rotated_position q a (‖z‖:ℂ) j
    have ht : dist (rotation q w) z = dist w (‖z‖:ℂ) := by
      simpa only [hq] using (rotation q).dist_map w (‖z‖:ℂ)
    rw [he]
    simp only [remoteSet, Set.mem_sdiff, mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map, hr, ht]
    rfl
  rw [costAt, costAt, hr, hd, hu]

theorem shadow_le (h : Valid s r t η) (hs : StripEntropy S M) (hc : 0 < c)
    (hz : z ∈ shell s r) (hy : (1+y)*‖z‖ ≤ r) :
    remoteLoss S y c ‖z‖ ≤ loss S (shadow s r c z) z := by
  rw [← remote_rotate]
  refine loss_le hs.submod hs.site ((remote_probe y c).window _)
    ((shadow_probe s r c).window _) (fun hh => hh.2 ?_) ?_
  · exact mem_ball_self (mul_pos hc (h.inner.trans_le (mem_shell.mp hz).2))
  intro u hu
  by_cases hb : u ∈ ball (0:ℂ) s
  · exact Or.inl (ball_subset_ball (mem_shell.mp hz).2 hb)
  exact Or.inr ⟨⟨ball_subset_ball hy hu.1,hb⟩,hu.2⟩

/-- A simple dimensionless margin makes the entire first wing
invisible to the remote test at all roots of that same wing. -/
theorem wing_ball (h : Valid s r t η) (hc : 0 < c) (ht : 0 ≤ t+η/2)
    (hm : 8*(r^2-r*s*(t+η/2)) ≤ c^2*s^2)
    (hz : z ∈ Geometry.Collar.Band.wing s r t η true) : dist z (r:ℂ) < c*s/2 := by
  obtain ⟨hu,hl⟩ := mem_shell.mp hz.1
  have hp := h.inner.trans_le hl
  have he : t+η/2 < z.re / ‖z‖ := h.wing_dir hz
  have hx := (mul_le_mul_of_nonneg_left hl ht).trans ((lt_div_iff₀ hp).mp he).le
  have hd : dist z (r:ℂ)^2 = ‖z‖^2 + r^2 - 2*r*z.re := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [← sq_lt_sq₀ dist_nonneg (div_pos (mul_pos hc h.inner) two_pos).le, hd]
  linarith only [hm, (sq_lt_sq₀ hp.le h.pos.le).mpr hu, mul_le_mul_of_nonneg_left hx h.pos.le]

theorem shadow_disjoint (h : Valid s r t η) (hc : 0 < c) (ht : 0 ≤ t+η/2)
    (hm : 8*(r^2-r*s*(t+η/2)) ≤ c^2*s^2) (hz : z ∈ focus s r t η δ) :
    Disjoint (shadow s r c z) (Geometry.Collar.Band.wing s r t η true) := by
  refine disjoint_left.mpr fun w hw ht' => hw.2 (mem_ball.mpr ?_)
  have he := add_lt_add (wing_ball h hc ht hm ht') (wing_ball h hc ht hm (focus_wing h hz))
  have hlt : c*s/2 + c*s/2 ≤ c*‖z‖ := by
    linarith only [mul_le_mul_of_nonneg_left (mem_shell.mp hz.1).2 hc.le]
  exact (dist_triangle_right w z (r:ℂ)).trans_lt (he.trans_le hlt)

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
