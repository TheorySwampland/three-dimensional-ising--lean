module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

/-! A fixed compact test for the susceptibility contribution at reciprocal meshes. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- For a fixed displacement factor `L`, one compact nonnegative test equals one on the
scaled boxes and on their translates by displacements in the box of radius `L * N`. -/
theorem exists_susceptibility_test (L : ℕ) :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧ (∀ z, 0 ≤ f z) ∧
      ∀ (N : ℕ), 0 < N → ∀ x ∈ box N, f (latticePoint (N : ℝ)⁻¹ x) = 1 ∧
        ∀ h ∈ box (L * N), f (latticePoint (N : ℝ)⁻¹ (x + h)) = 1 := by
  let b : ContDiffBump (0 : Point 2) := ⟨(L : ℝ) + 1, (L : ℝ) + 2, by positivity, by linarith⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hone (z : Point 2) (hz : ‖z‖ ≤ (L : ℝ) + 1) : f z = 1 :=
    b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  refine ⟨f, b.hasCompactSupport, b.nonneg', ?_⟩
  intro N hN
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbox (R : ℕ) (x : Site) (hx : x ∈ box R) :
      ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ (R : ℝ) / N := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hN'),
      ← div_eq_inv_mul, div_le_div_iff_of_pos_right hN', abs_le]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  intro x hx
  have hx₁ : ‖latticePoint (N : ℝ)⁻¹ x‖ ≤ 1 := by
    simpa only [div_self hN'.ne'] using hbox N x hx
  refine ⟨hone _ (hx₁.trans (le_add_of_nonneg_left (Nat.cast_nonneg L))), ?_⟩
  intro h hh
  have hhL : ‖latticePoint (N : ℝ)⁻¹ h‖ ≤ (L : ℝ) := by
    simpa only [Nat.cast_mul, mul_div_cancel_right₀ _ hN'.ne'] using hbox (L * N) h hh
  have hadd : latticePoint (N : ℝ)⁻¹ (x + h) =
      latticePoint (N : ℝ)⁻¹ x + latticePoint (N : ℝ)⁻¹ h := by
    funext i
    simp [latticePoint, Pi.add_apply, mul_add]
  apply hone
  rw [hadd]
  exact (norm_add_le _ _).trans (by linarith)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
