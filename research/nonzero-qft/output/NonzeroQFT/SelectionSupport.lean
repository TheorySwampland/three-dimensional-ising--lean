module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization

/-! Compact support restricts a lattice test to finitely many sites at each positive mesh. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Every compactly supported test vanishes on the lattice outside some box. -/
theorem exists_box_of_hasCompactSupport {a : ℝ} (ha : 0 < a) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ R : ℕ, ∀ x : Site, x ∉ box R → f (latticePoint a x) = 0 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point 2)).mp hf.isBounded
  obtain ⟨R, hR⟩ := exists_nat_ge (r / a)
  refine ⟨R, fun x hx ↦ by_contra fun hfx ↦ hx ?_⟩
  have hmem : latticePoint a x ∈ tsupport (f : Point 2 → ℝ) := subset_closure hfx
  have hnorm : ‖latticePoint a x‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hr hmem
  apply Fintype.mem_piFinset.mpr
  intro i
  have hcoord := (norm_le_pi_norm (latticePoint a x) i).trans hnorm
  rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos ha] at hcoord
  have habs : |(x i : ℝ)| ≤ (R : ℝ) := (le_div_iff₀' ha).mpr hcoord |>.trans hR
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
