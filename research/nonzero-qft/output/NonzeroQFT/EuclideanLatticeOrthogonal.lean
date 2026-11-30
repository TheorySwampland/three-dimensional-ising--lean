module

public import NonzeroQFT.FreeTupleMoment
public import NonzeroQFT.SelectionSymmetry

/-! Orthogonal lattice symmetries of every ordered spin moment. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

private theorem boxTupleMoment_relabel (β : ℝ) (r : ℕ) (e : Site ≃ Site)
    (he : ∀ x, e x ∈ box r ↔ x ∈ box r)
    (hw : ∀ σ : BoxConfig r, weight β .free (boxConfigEquiv e he σ) = weight β .free σ)
    {n : ℕ} (z : Fin n → Site) :
    boxExpectation r β .free (fun σ => ∏ k, localSpin .free σ (e (z k))) =
      boxExpectation r β .free (fun σ => ∏ k, localSpin .free σ (z k)) := by
  unfold boxExpectation
  congr 1
  apply Fintype.sum_equiv (boxConfigEquiv e he)
  intro σ
  rw [hw]
  simp_rw [localSpin_boxConfigEquiv]

/-- A relabeling preserving the free Gibbs weights in every box preserves all tuple moments. -/
theorem IsFreeBoundaryState.tupleMoment_relabel {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (e : Site ≃ Site) (he : ∀ (r : ℕ) x, e x ∈ box r ↔ x ∈ box r)
    (hw : ∀ (r : ℕ) (σ : BoxConfig r), weight β .free (boxConfigEquiv e (he r) σ) =
      weight β .free σ) {n : ℕ} (z : Fin n → Site) :
    (∫ σ, ∏ k, spinValue σ (e (z k)) ∂ν.toMeasure) =
      ∫ σ, ∏ k, spinValue σ (z k) ∂ν.toMeasure :=
  tendsto_nhds_unique (hν.tendsto_boxTupleMoment (e ∘ z))
    ((hν.tendsto_boxTupleMoment z).congr fun r =>
      (boxTupleMoment_relabel β r e (he r) (hw r) z).symm)

/-- Simultaneously reflecting one coordinate preserves every critical spin moment. -/
theorem CriticalState.tupleMoment_reflect (ν : CriticalState) {n : ℕ} (z : Fin n → Site)
    (i : Fin 3) :
    (∫ σ, ∏ k, spinValue σ (Function.update (z k) i (-z k i)) ∂ν.val.toMeasure) =
      ∫ σ, ∏ k, spinValue σ (z k) ∂ν.val.toMeasure :=
  ν.property.tupleMoment_relabel (reflectSite i) (reflectSite_mem_box_iff i)
    (fun r => weight_reflectSite i r criticalBeta) z

/-- Exchanging the zeroth coordinate with another coordinate preserves every critical spin moment. -/
theorem CriticalState.tupleMoment_swap (ν : CriticalState) {n : ℕ} (z : Fin n → Site)
    (i : Fin 3) :
    (∫ σ, ∏ k, spinValue σ (fun j => z k (Equiv.swap 0 i j)) ∂ν.val.toMeasure) =
      ∫ σ, ∏ k, spinValue σ (z k) ∂ν.val.toMeasure :=
  ν.property.tupleMoment_relabel (swapSite i) (swapSite_mem_box i)
    (fun r => weight_swapSite i r criticalBeta) z

private theorem neg_mem_box_iff (r : ℕ) (x : Site) : -x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor <;> intro hx j <;> specialize hx j
  · change -(r : ℤ) ≤ -x j ∧ -x j ≤ (r : ℤ) at hx
    omega
  · change -(r : ℤ) ≤ -x j ∧ -x j ≤ (r : ℤ)
    omega

/-- Simultaneous inversion through the origin preserves every critical spin moment. -/
theorem CriticalState.tupleMoment_neg (ν : CriticalState) {n : ℕ} (z : Fin n → Site) :
    (∫ σ, ∏ k, spinValue σ (-z k) ∂ν.val.toMeasure) =
      ∫ σ, ∏ k, spinValue σ (z k) ∂ν.val.toMeasure := by
  refine ν.property.tupleMoment_relabel (Equiv.neg Site) neg_mem_box_iff ?_ z
  intro r σ
  refine weight_eq_of_neighborPerm (Equiv.neg Site) (Equiv.refl (Fin 3)) ?_
    (neg_mem_box_iff r) criticalBeta σ
  intro x i
  right
  change -(x + Pi.single i 1) = -x - Pi.single i 1 ∧
    -(x - Pi.single i 1) = -x + Pi.single i 1
  simp [sub_eq_add_neg, add_comm]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
