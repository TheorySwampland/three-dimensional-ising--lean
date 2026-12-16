module

public import UniqueCFT.Entropy.Loop.Chord

/-! The angular size of the intersection of a moving disk with a
concentric circle. All angles are taken on a single branch during the
first quarter-turn. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric

/-- Half-length of the angular arc at radius ρ, by the cosine law. -/
def cutCos (d r ρ : ℝ) : ℝ := (ρ ^ 2 + d ^ 2 - r ^ 2) / (2 * ρ * d)

def aperture (d r ρ : ℝ) : ℝ := arccos (cutCos d r ρ)

/-- The open annulus of the sweep, in radial coordinates. -/
def radial (d r : ℝ) := Ioo (d - r) (d + r)

variable {d r ρ θ φ : ℝ}

theorem Gap.inner_pos (h : Gap d r) : 0 < d - r := by linarith [h.pos, h.margin]

theorem Gap.radius (h : Gap d r) (hp : ρ ∈ radial d r) : 0 < ρ := h.inner_pos.trans hp.1

theorem Gap.cut_bounds (h : Gap d r) (hp : ρ ∈ radial d r) :
    0 < cutCos d r ρ ∧ cutCos d r ρ < 1 := by
  have hd := h.large
  have hr := h.radius hp
  have ht : 0 < 2 * ρ * d := by positivity
  rw [cutCos, div_lt_one ht]
  have hs : (ρ - d) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [hp.1]) (by linarith [hp.2])
  exact ⟨div_pos (by linarith only [h.spaced, sq_nonneg ρ, sq_nonneg d, sq_pos_of_pos h.pos]) ht,
    by linarith only [hs]⟩

theorem Gap.aperture_bounds (h : Gap d r) (hp : ρ ∈ radial d r) :
    aperture d r ρ ∈ Ioo 0 (π / 2) := by
  obtain ⟨hl, hu⟩ := h.cut_bounds hp
  refine ⟨arccos_pos.mpr hu, ?_⟩
  rw [aperture, ← arccos_zero]
  exact strictAntiOn_arccos (by norm_num) ⟨by linarith, hu.le⟩ hl

theorem Gap.aperture_cos (h : Gap d r) (hp : ρ ∈ radial d r) :
    cos (aperture d r ρ) = cutCos d r ρ := by
  obtain ⟨hl, hu⟩ := h.cut_bounds hp
  exact cos_arccos (by linarith) hu.le

theorem radius_distance (hp : 0 < ρ) (d φ θ : ℝ) :
    dist (orbit ρ φ) (orbit d θ) ^ 2 = ρ ^ 2 + d ^ 2 - 2 * ρ * d * cos (φ - θ) := by
  rw [distance_sq, orbit_norm hp, projection, orbit_re, orbit_im, cos_sub]
  ring

/-- A hit at either limiting angle is exactly on the disk boundary. -/
theorem Gap.hit (h : Gap d r) (hp : ρ ∈ radial d r) (θ : ℝ) :
    dist (orbit ρ (θ + aperture d r ρ)) (orbit d θ) = r := by
  have hm := mul_pos (mul_pos two_pos (h.radius hp)) h.large
  apply (sq_eq_sq₀ dist_nonneg h.pos.le).mp
  rw [radius_distance (h.radius hp), add_sub_cancel_left, h.aperture_cos hp, cutCos,
    mul_div_cancel₀ _ hm.ne']
  ring

theorem Gap.disk_iff (h : Gap d r) (hp : ρ ∈ radial d r) (hφ : φ ∈ Ioc (-π) π)
    (hθ : θ ∈ Icc 0 (π/2)) :
    dist (orbit ρ φ) (orbit d θ) < r ↔ |φ - θ| < aperture d r ρ := by
  have hm := mul_pos (mul_pos two_pos (h.radius hp)) h.large
  have hc := h.aperture_bounds hp
  have he : dist (orbit ρ φ) (orbit d θ) < r ↔
      cos (aperture d r ρ) < cos |φ - θ| := by
    rw [← sq_lt_sq₀ dist_nonneg h.pos.le, radius_distance (h.radius hp), cos_abs,
      h.aperture_cos hp, cutCos, div_lt_iff₀ hm]
    constructor <;> intro ha <;> linarith only [ha]
  rw [he]
  constructor
  · intro hx
    have ht : |φ - θ| < π / 2 := by
      have hu : |φ - θ| ≤ π + π / 2 := abs_le.mpr
        ⟨by linarith [hφ.1, hθ.2], by linarith [pi_pos, hφ.2, hθ.1]⟩
      by_contra! hn
      rw [h.aperture_cos hp] at hx
      exact (cos_nonpos_of_pi_div_two_le_of_le hn hu).not_gt ((h.cut_bounds hp).1.trans hx)
    by_contra! hn
    exact hx.not_ge (cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [pi_pos]) hn)
  exact fun hx => cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) hc.2.le hx

end UniqueCFT.Entropy.Sweep.ArcLoop
end
