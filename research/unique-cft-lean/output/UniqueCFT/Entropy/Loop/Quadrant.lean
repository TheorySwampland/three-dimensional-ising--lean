module

public import UniqueCFT.Entropy.Loop.Orbit
public import UniqueCFT.Geometry.LoopReading

/-! Identify each block of four angular increments with a signed
quadrant. The fifth quadrant uses unwrapped angles beyond 2π. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Geometry

variable {d a b s t : ℝ}

theorem path_turn (d a b s : ℝ) :
    path d (s + a) (s + b) = rotation (Circle.exp s) '' path d a b := by
  ext z
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨_, ⟨θ - s, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩,
      by rw [turn, add_sub_cancel]⟩
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨s + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, (turn _ _ _).symm⟩

theorem next_quarter (h : path d a b = quarter (d/2) s t) :
    path d (π/2 + a) (π/2 + b) = quarter (d/2) (-t) s := by
  rw [path_turn, h]
  let e := rotation (Circle.exp (π / 2))
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  change e x ∈ e '' quarter _ _ _ ↔ _
  rw [e.injective.mem_set_image]
  have he : e x = Complex.I * x := by
    rw [show e = rotation (Circle.exp (π / 2)) from rfl, rotation_apply, Circle.coe_exp,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hn := e.norm_map x
  simp only [quarter, mem_ofPred_eq, hn]
  rw [he, Complex.I_mul_re, Complex.I_mul_im, neg_mul_neg]
  tauto

theorem path₀ (hd : 0 < d) :
    path d 0 (4 * angleWidth) = quarter (d/2) 1 1 := by
  rw [show 4 * angleWidth = π / 2 by unfold angleWidth; ring]
  ext z
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨by rw [orbit_norm hd]; ring, ?_, ?_⟩
    · rw [one_mul, orbit_re]
      exact mul_nonneg hd.le (cos_nonneg_of_mem_Icc
        ⟨by linarith [pi_pos, hθ.1], hθ.2⟩)
    · rw [one_mul, orbit_im]
      exact mul_nonneg hd.le (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos, hθ.2]))
  · rintro ⟨hz, h₁, h₂⟩
    rw [one_mul] at h₁ h₂
    refine ⟨z.arg, ⟨Complex.arg_nonneg_iff.mpr h₂, Complex.arg_le_pi_div_two_iff.mpr (Or.inl h₁)⟩, ?_⟩
    rw [show 2 * (d / 2) = d by ring] at hz
    rw [orbit, Circle.coe_exp, ← hz, Complex.norm_mul_exp_arg_mul_I]

theorem path₁ (hd : 0 < d) :
    path d (4 * angleWidth) (8 * angleWidth) = quarter (d/2) (-1) 1 := by
  convert next_quarter (path₀ hd) using 2 <;> unfold angleWidth <;> ring

theorem path₂ (hd : 0 < d) :
    path d (8 * angleWidth) (12 * angleWidth) = quarter (d/2) (-1) (-1) := by
  convert next_quarter (path₁ hd) using 2 <;> unfold angleWidth <;> ring

theorem path₃ (hd : 0 < d) :
    path d (12 * angleWidth) (16 * angleWidth) = quarter (d/2) 1 (-1) := by
  have h := next_quarter (path₂ hd)
  rw [neg_neg] at h
  convert h using 2 <;> unfold angleWidth <;> ring

theorem path₄ (hd : 0 < d) :
    path d (16 * angleWidth) (20 * angleWidth) = quarter (d/2) 1 1 := by
  have h := next_quarter (path₃ hd)
  rw [neg_neg] at h
  convert h using 2 <;> unfold angleWidth <;> ring

end UniqueCFT.Entropy.Sweep.ArcLoop
end
