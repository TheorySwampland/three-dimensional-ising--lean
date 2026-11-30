module

public import NonzeroQFT.SpinCylinder

/-! Limits of free-box expectations of arbitrary real observables on finitely many spins. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped BigOperators Topology

private theorem boxExpectation_eq_sum_cylinder (β : ℝ) (r : ℕ)
    (s : Finset Site) (F : (↥s → Bool) → ℝ) :
    boxExpectation r β .free (fun σ =>
      if h : s ⊆ box r then F (fun i => σ ⟨i.val, h i.property⟩) else 0) =
      ∑ p : (↥s → Bool), boxCylinderProbability β r s p * F p := by
  classical
  unfold boxExpectation boxCylinderProbability
  simp only [boxExpectation, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hs : s ⊆ box r
  · let q : ↥s → Bool := fun i => σ ⟨i.val, hs i.property⟩
    rw [dite_eq_left hs, Finset.sum_eq_single q]
    · have hmatch : ∀ i : ↥s, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = q i :=
        fun i => ⟨hs i.property, rfl⟩
      simp only [ite_eq_left hmatch, one_mul]
      exact mul_comm _ _
    · intro p _ hp
      have hn : ¬ ∀ i : ↥s, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = p i :=
        fun h => hp (funext fun i => (h i).choose_spec.symm)
      rw [ite_eq_right hn, zero_mul, zero_mul]
    · simp
  · have hn (p : ↥s → Bool) :
        ¬ ∀ i : ↥s, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = p i :=
      fun h => hs fun x hx => (h ⟨x, hx⟩).choose
    simp only [dite_eq_right hs, ite_eq_right (hn _), zero_mul, Finset.sum_const_zero]

/-- Cylinder convergence gives convergence of every observable on a finite set of spins.
The finite-box observable is extended by zero on boxes that omit a required site. -/
theorem IsFreeBoundaryState.tendsto_boxObservable {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (s : Finset Site) (F : (↥s → Bool) → ℝ) :
    Tendsto (fun r => boxExpectation r β .free (fun σ =>
      if h : s ⊆ box r then F (fun i => σ ⟨i.val, h i.property⟩) else 0)) atTop
      (𝓝 (∫ σ, F (fun i => σ i.val) ∂ν.toMeasure)) := by
  simp only [boxExpectation_eq_sum_cylinder, integral_spinCylinderObservable]
  exact tendsto_finsetSum _ fun p _ => (hν s p).mul_const (F p)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
