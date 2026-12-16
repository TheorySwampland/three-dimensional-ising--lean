module

public import UniqueCFT.Geometry.Roll.Axis
public import UniqueCFT.Entropy.Roll.Band
public import UniqueCFT.Entropy.Roll.Path
public import UniqueCFT.Entropy.Inner.Drop

/-! A positive-width interval of orientations places a paying root
strictly on the front cap and the guard strictly behind the diameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Metric Real

variable {s r t η δ θ φ : ℝ} {i : Bool} {z w : ℂ}

theorem axis_projection {x : ℂ} (w : ℂ) :
    ‖x‖ * (rotation (direction x) w).re = (x*w).re := by
  have he : (‖x‖ : ℂ) * rotation (direction x) w = x*w := by
    rw [rotation_apply, ← mul_assoc, norm_mul_direction]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using congrArg Complex.re he

theorem axis_rotates (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hz : z ∈ pay s r δ i) :
    ∃ q : Circle, δ*‖z‖ ≤ (rotation q z).re ∧
      ∀ w ∈ guard s r t η i, (rotation q w).re ≤ -(6*δ*‖w‖) := by
  let x := axis δ i z
  have hh : 0 < ‖x‖ := zero_lt_one.trans_le (axis_norm _ _ _)
  have hu : ‖x‖ ≤ 2 := axis_short hδ.le (narrow h hd) _ _
  refine ⟨direction x, ?_, ?_⟩
  · rw [← mul_le_mul_iff_right₀ hh, axis_projection]
    exact (mul_le_mul_of_nonneg_right hu (mul_nonneg hδ.le (norm_nonneg z))).trans
      ((mul_assoc 2 δ ‖z‖).symm.trans_le (axis_root hδ (narrow h hd) hz.2))
  intro w hw
  rw [← mul_le_mul_iff_right₀ hh, axis_projection]
  have hv : (x*w).re ≤ -(12*δ*‖w‖) := axis_guard hδ (guard_height h hd hw) z
  apply hv.trans
  rw [mul_neg, neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)

theorem cap_orbit (r θ : ℝ) : capPoint r 0 θ = ArcLoop.orbit r (π/2 - θ) := by
  apply Complex.ext
  · rw [capPoint_re, ArcLoop.orbit_re, cos_pi_div_two_sub, zero_add]
  rw [capPoint_im, ArcLoop.orbit_im, sin_pi_div_two_sub]

theorem cap_coordinate (hz : 0 < z.re) :
    ∃ θ ∈ Ioo 0 π, z = capPoint ‖z‖ 0 θ := by
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  refine ⟨π/2-z.arg, ⟨by linarith [hh.2], by linarith [hh.1]⟩, ?_⟩
  rw [cap_orbit, sub_sub_cancel, ArcLoop.orbit_arg]

theorem turn_cap (r θ φ : ℝ) :
    rotation (Circle.exp (θ-φ)) (capPoint r 0 θ) = capPoint r 0 φ := by
  rw [cap_orbit, cap_orbit, ArcLoop.turn, show θ-φ + (π/2-θ) = π/2-φ by ring]

theorem turn_dist (w : ℂ) (θ : ℝ) :
    |(rotation (Circle.exp θ) w).re - w.re| ≤ |θ| * ‖w‖ := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [rotation_apply, ← sub_one_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  rw [Circle.coe_exp, mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem turn_concat (q p : Circle) (w : ℂ) :
    rotation (p*q) w = rotation p (rotation q w) := by
  simp only [rotation_apply, Circle.coe_mul, mul_assoc]

theorem axis_sector (h : Valid s r t η) (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|)
    (hz : z ∈ pay s r δ i) :
    ∃ θ : ℝ, Ioo (θ-δ/2) (θ+δ/2) ⊆ Ioo (δ/2) (π-δ/2) ∧
      ∀ φ ∈ Ioo (θ-δ/2) (θ+δ/2), δ/2 ≤ sin φ ∧
        ∃ q : Circle, rotation q z = capPoint ‖z‖ 0 φ ∧
          ∀ w ∈ guard s r t η i, (rotation q w).re ≤ -(δ*‖w‖) := by
  have hp := h.inner.trans_le (mem_shell.mp hz.1).2
  obtain ⟨q, hq, hw⟩ := axis_rotates h hδ hd hz
  obtain ⟨θ,hθ,he⟩ := cap_coordinate ((mul_pos hδ hp).trans_le hq)
  rw [LinearIsometryEquiv.norm_map] at he
  have hs : δ ≤ sin θ := by
    rwa [he, capPoint_re, zero_add, mul_comm, mul_le_mul_iff_right₀ hp] at hq
  have hx := hs.trans (sin_le hθ.1.le)
  have hy : δ ≤ π-θ := by
    rw [← sin_pi_sub] at hs
    exact hs.trans (sin_le (sub_nonneg.mpr hθ.2.le))
  refine ⟨θ, fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
  intro φ hφ
  have ha : |θ-φ| ≤ δ/2 := abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
  have hu (w : ℂ) := (turn_dist (rotation q w) (θ-φ)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  simp only [LinearIsometryEquiv.norm_map] at hu
  have ht : rotation (Circle.exp (θ-φ) * q) z = capPoint ‖z‖ 0 φ := by
    rw [turn_concat, he, turn_cap]
  refine ⟨?_, _, ht, ?_⟩
  · rw [turn_concat] at ht
    have hl := (abs_le.mp (hu z)).1
    rw [ht, capPoint_re, zero_add] at hl
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,hq]
  intro w hmem
  rw [turn_concat]
  linarith only [hw w hmem,(abs_le.mp (hu w)).2,mul_nonneg hδ.le (norm_nonneg w)]

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
