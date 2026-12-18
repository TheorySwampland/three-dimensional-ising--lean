module

public import StressTensor.Agreement.Cut
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Exact exterior identity. The same lattice-centered mask occurs on
the configuration integral and on each magnetic leg of the spin product. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    {m : ℕ} {a : ℝ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

/-- The cutoff is evaluated on the physical locations of lattice nodes. -/
def cutTable (H : Point 2 → Tensor) (f : Fin m → RealTest) (ρ a : ℝ) (r : Node m) : ℝ :=
  if ∀ i, ρ ≤ ‖latticePoint a (r.2 i) - latticePoint a r.1‖ then table ν z ℓ H f a r else 0

theorem cutStep_eq_cutTable (H : Point 2 → Tensor) (f : Fin m → RealTest) (ρ a : ℝ)
    (p : Position m) : cutStep ν z ℓ H f ρ a p = cutTable ν z ℓ H f ρ a (select a p) := by
  unfold cutStep cutTable
  split
  · rename_i h
    exact Set.indicator_of_mem (show p ∈ cut ρ a from h) _
  · rename_i h
    exact Set.indicator_of_notMem (show p ∉ cut ρ a from h) _

private theorem cut_product (a ρ : ℝ) (x : Site)
    (S : Fin m → Finset Site) (hS : ∀ i y, y ∉ S i → f i (latticePoint a y) = 0)
    (σ : SpinConfiguration) :
    (∏ i, ∑' y, if ρ ≤ ‖latticePoint a y - latticePoint a x‖ then
      ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0) =
      ∑ q ∈ Fintype.piFinset S,
        if ∀ i, ρ ≤ ‖latticePoint a (q i) - latticePoint a x‖ then
          (a ^ 3) ^ m * (∏ i, (z a : ℝ) * spinValue σ (q i)) *
            ∏ i, f i (latticePoint a (q i)) else 0 := by
  classical
  have he (i : Fin m) : (∑' y, if ρ ≤ ‖latticePoint a y - latticePoint a x‖ then
        ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0) =
      ∑ y ∈ S i, if ρ ≤ ‖latticePoint a y - latticePoint a x‖ then
        a ^ 3 * ((z a : ℝ) * spinValue σ y) * f i (latticePoint a y) else 0 := by
    rw [tsum_eq_sum (s := S i) (fun y hy => by simp [hS i y hy])]
    refine Finset.sum_congr rfl fun y _ => ?_
    split <;> ring
  simp only [he]
  rw [Finset.prod_univ_sum (κ := fun _ : Fin m => Site)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.prod_ite_zero, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const]
  congr 1

private theorem cut_site (ha : 0 < a) (H : Point 2 → Tensor)
    (S : Fin m → Finset Site) (hS : ∀ i y, y ∉ S i → f i (latticePoint a y) = 0)
    (x : Site) (ρ : ℝ) :
    (∫ σ, contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
      (∏ i, ∑' y, if ρ ≤ ‖latticePoint a y - latticePoint a x‖ then
        ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0)
      ∂ν.val.toMeasure) =
      ∑ q ∈ Fintype.piFinset S, (a ^ 3 * (a ^ 3) ^ m) * cutTable ν z ℓ H f ρ a (x, q) := by
  classical
  simp only [cut_product z a ρ x S hS, Finset.mul_sum,
    contract_comm (latticeTensor ℓ _ _) (H _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : ∀ i, ρ ≤ ‖latticePoint a (q i) - latticePoint a x‖
    · simp only [cutTable, ite_eq_left h, table, latticeMoment, Fin.prod_univ_one,
        Matrix.cons_val_zero]
      rw [← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      field_simp
    simp [cutTable, h]
  · intro q _
    by_cases h : ∀ i, ρ ≤ ‖latticePoint a (q i) - latticePoint a x‖
    · simp only [ite_eq_left h]
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      fun_prop
    simp [h]

/-- Exact formula for deleting the magnetic legs in a lattice-centered
cube. No separation of the continuum windows is assumed. -/
theorem integral_cutStep (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f) (ρ : ℝ) :
    (∫ p, cutStep ν z ℓ H f ρ a p) =
    ∑' x, ∫ σ, contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
      (∏ i, ∑' y, if ρ ≤ ‖latticePoint a y - latticePoint a x‖ then
        ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0)
      ∂ν.val.toMeasure := by
  classical
  obtain ⟨D, hD⟩ := finite_tensor ha hH
  obtain ⟨S, hS⟩ := finite_magnetic ha hf
  have hz (r : Node m) (hr : r ∉ D ×ˢ Fintype.piFinset S) :
      cutTable ν z ℓ H f ρ a r = 0 := by
    unfold cutTable
    split
    · apply table_zero
      by_cases hd : r.1 ∈ D
      · have hn : ¬ ∀ i, r.2 i ∈ S i :=
          fun h => hr (Finset.mem_product.mpr ⟨hd, Fintype.mem_piFinset.mpr h⟩)
        obtain ⟨i, hi⟩ := not_forall.mp hn
        exact Or.inr ⟨i, hS i _ hi⟩
      exact Or.inl (hD _ hd)
    · rfl
  have he := (integral_select ha (cutTable ν z ℓ H f ρ a) _ hz).2
  simp_rw [cutStep_eq_cutTable]
  rw [he, Finset.sum_product, tsum_eq_sum (s := D)]
  · exact Finset.sum_congr rfl fun x _ => (cut_site ν z ℓ ha H S hS x ρ).symm
  · intro x hx
    simp [hD x hx, contract]

end StressTensor.Agreement
end
