module

public import UniqueCFT.Geometry.Pulse.Develop

/-! Horizontal open disks give a neighborhood basis of double cones at
every point of the horizontal plane. Both null-coordinate feet of a
point belong to its shadow. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Metric

theorem other_foot_mem (p : Point) : (⟨p.2.1, p.1⟩ : ℂ) ∈ shadow p := by
  rw [mem_shadow]
  simp [spacelike, plane]

/-- The product metric of the null coordinates is bounded directly by
the planar disk radius. No enlargement by a dimension factor is needed. -/
theorem develop_ball_subset_ball (z : ℂ) (r : ℝ) :
    develop (ball z r) ⊆ ball (plane z) r := by
  intro p hp
  have h₁ := mem_ball.mp (hp (other_foot_mem p))
  have h₂ := mem_ball.mp (hp (foot_mem p))
  rw [dist_eq_norm] at h₁ h₂
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
  simp only [Real.dist_eq, plane]
  exact ⟨(Complex.abs_im_le_norm _).trans_lt h₁, (Complex.abs_re_le_norm _).trans_lt h₂,
    (Complex.abs_im_le_norm _).trans_lt h₂⟩

theorem exists_small_develop {z : ℂ} {U : Set Point} (ho : IsOpen U)
    (hz : plane z ∈ U) : ∃ r : ℝ, 0 < r ∧ develop (ball z r) ⊆ U := by
  obtain ⟨r, hr, hs⟩ := isOpen_iff.mp ho _ hz
  exact ⟨r, hr, (develop_ball_subset_ball z r).trans hs⟩

theorem exists_small_image_develop {z : ℂ} {U : Set Point} {f : Point → Point}
    (hf : Continuous f) (ho : IsOpen U) (hz : f (plane z) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ f '' develop (ball z r) ⊆ U := by
  obtain ⟨r, hr, hs⟩ := exists_small_develop (ho.preimage hf) hz
  exact ⟨r, hr, image_subset_iff.mpr hs⟩

end UniqueCFT.Geometry.Pulse
end
