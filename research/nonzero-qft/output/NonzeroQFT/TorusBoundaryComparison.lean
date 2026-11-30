module

public import NonzeroQFT.TorusBoundaryComparisonEnergy
public import NonzeroQFT.TorusBoundaryComparisonSpin

/-! Domination of finite-volume Ising spin expectations by the all-plus boundary. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- For every interior site the magnetization with a bounded, signed exterior
is dominated in absolute value by the comparator's all-plus magnetization. -/
theorem abs_boxExteriorExpectation_spin_le_plus (r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (b : Site → ℝ) (hb : ∀ x ∉ box r, |b x| ≤ 1) (x : Site) (hx : x ∈ box r) :
    |boxExteriorExpectation r β b (fun σ => localSpin .plus σ x)| ≤
      boxExpectation r β .plus (fun σ => localSpin .plus σ x) := by
  simpa only [boxExteriorSpin_of_mem hx, localSpin, dite_eq_left hx] using
    abs_boxExteriorExpectation_le_plusWeight r hβ b hb ⟨x,hx⟩

/-- The comparison at the origin holds for any fixed exterior spin configuration. -/
theorem abs_boxExteriorExpectation_origin_le_plus (r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (b : Site → ℝ) (hb : ∀ x ∉ box r, |b x| ≤ 1) :
    |boxExteriorExpectation r β b (fun σ => localSpin .plus σ 0)| ≤
      boxExpectation r β .plus (fun σ => localSpin .plus σ 0) :=
  abs_boxExteriorExpectation_spin_le_plus r hβ b hb 0 (by simp [box,Fintype.mem_piFinset])

/-- Ferromagnetic plus-boundary magnetization is nonnegative at every interior site. -/
theorem boxExpectation_plus_spin_nonneg (r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (x : Site) (hx : x ∈ box r) :
    0 ≤ boxExpectation r β .plus (fun σ => localSpin .plus σ x) :=
  (abs_nonneg _).trans (abs_boxExteriorExpectation_spin_le_plus r hβ (fun _ => 1) (by simp) x hx)

/-- Without dividing by the conditional partition function, the signed magnetization
numerator is bounded by that partition function times the plus-boundary magnetization. -/
theorem abs_boxExterior_spin_sum_le_plus (r : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (b : Site → ℝ) (hb : ∀ x ∉ box r, |b x| ≤ 1) (x : Site) (hx : x ∈ box r) :
    |∑ σ : BoxConfig r, localSpin .plus σ x * boxExteriorWeight r β b σ| ≤
      boxExpectation r β .plus (fun σ => localSpin .plus σ x) * (∑ σ, boxExteriorWeight r β b σ) := by
  have hZ := boxExteriorPartition_pos r β b
  have h := abs_boxExteriorExpectation_spin_le_plus r hβ b hb x hx
  rw [boxExteriorExpectation, abs_div, abs_of_pos hZ] at h
  exact (div_le_iff₀ hZ).mp h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
