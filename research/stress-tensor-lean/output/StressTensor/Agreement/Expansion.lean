module

public import StressTensor.Agreement.Cell
public import StressTensor.Template
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport

/-! The step integral equals the exact smeared lattice moment. Neither
disjointness of the supports nor a limit estimate is used here. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)

variable {m : ℕ} {a : ℝ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)

/-- Moment times all test values at a fixed tuple of sites. -/
def table (H : Point 2 → Tensor) (f : Fin m → RealTest) (a : ℝ) (r : Node m) : ℝ :=
  latticeMoment ν z ℓ a ![r.1] r.2 ![H (latticePoint a r.1)] *
    ∏ i, f i (latticePoint a (r.2 i))

/-- The table read on the half-open nearest-site cells. -/
def step (H : Point 2 → Tensor) (f : Fin m → RealTest) (a : ℝ) (p : Position m) : ℝ :=
  table ν z ℓ H f a (select a p)

theorem finite_tensor (ha : 0 < a) (hH : IsTensorTest H) :
    ∃ S : Finset Site, ∀ x ∉ S, H (latticePoint a x) = 0 := by
  classical
  obtain ⟨R, hR⟩ := hH.1.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (R / a)
  refine ⟨box n, fun x hx => by_contra fun h => hx ?_⟩
  have hb := hR _ (subset_tsupport H h)
  apply Fintype.mem_piFinset.mpr
  intro i
  have hcoord := (norm_le_pi_norm (latticePoint a x) i).trans hb
  rw [latticePoint, Real.norm_eq_abs, abs_mul, abs_of_pos ha] at hcoord
  have habs : |(x i : ℝ)| ≤ (n : ℝ) := ((le_div_iff₀' ha).mpr hcoord).trans hn
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem finite_magnetic (ha : 0 < a) (hf : IsCompactFamily f) :
    ∃ S : Fin m → Finset Site, ∀ i x, x ∉ S i → f i (latticePoint a x) = 0 := by
  choose R hR using fun i => exists_box_of_hasCompactSupport ha (hf i)
  exact ⟨fun i => box (R i), hR⟩

private theorem product_expansion (ha : 0 < a)
    (S : Fin m → Finset Site) (hS : ∀ i x, x ∉ S i → f i (latticePoint a x) = 0)
    (σ : SpinConfiguration) :
    (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) =
      ∑ q ∈ Fintype.piFinset S, (a ^ 3) ^ m *
        (∏ i, (z a : ℝ) * spinValue σ (q i)) * ∏ i, f i (latticePoint a (q i)) := by
  classical
  have he (i : Fin m) : (z a : ℝ) * rawMagnetization a σ (f i) =
      ∑ x ∈ S i, a ^ 3 * ((z a : ℝ) * spinValue σ x) * f i (latticePoint a x) := by
    have hraw : rawMagnetization a σ (f i) =
        ∑' x, a ^ 3 * spinValue σ x * f i (latticePoint a x) :=
      rawMagnetization_apply_eq_tsum ha σ (f i)
    rw [hraw, tsum_eq_sum (s := S i) (fun x hx => by rw [hS i x hx, mul_zero]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [Finset.prod_univ_sum (κ := fun _ : Fin m => Site)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const]

private theorem fixed_site (ha : 0 < a) (H : Point 2 → Tensor)
    (S : Fin m → Finset Site) (hS : ∀ i x, x ∉ S i → f i (latticePoint a x) = 0)
    (x : Site) :
    (∫ σ, contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
      (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure) =
      ∑ q ∈ Fintype.piFinset S, (a ^ 3 * (a ^ 3) ^ m) * table ν z ℓ H f a (x, q) := by
  classical
  simp only [product_expansion z ha S hS, Finset.mul_sum,
    contract_comm (latticeTensor ℓ _ _) (H _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [table, latticeMoment, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    field_simp
  · intro q _
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem table_zero {r : Node m} (h : H (latticePoint a r.1) = 0 ∨
    ∃ i, f i (latticePoint a (r.2 i)) = 0) : table ν z ℓ H f a r = 0 := by
  rcases h with h | ⟨i, hi⟩
  · simp [table, h, latticeMoment, contract]
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)

/-- Physical cell volume at the stress site cancels a⁻³ exactly. At the
magnetic sites the surviving cell volumes are precisely those of the
raw magnetization, also when the labels or lattice sites repeat. -/
theorem integral_step (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    Integrable (step ν z ℓ H f a) volume ∧
    (∫ p, step ν z ℓ H f a p) = smearedMoment ν z ℓ a H f := by
  classical
  obtain ⟨D, hD⟩ := finite_tensor ha hH
  obtain ⟨S, hS⟩ := finite_magnetic ha hf
  have hz (r : Node m) (hr : r ∉ D ×ˢ Fintype.piFinset S) :
      table ν z ℓ H f a r = 0 := by
    apply table_zero
    by_cases hd : r.1 ∈ D
    · have hn : ¬ ∀ i, r.2 i ∈ S i :=
        fun h => hr (Finset.mem_product.mpr ⟨hd, Fintype.mem_piFinset.mpr h⟩)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      exact Or.inr ⟨i, hS i _ hi⟩
    exact Or.inl (hD _ hd)
  obtain ⟨hi, he⟩ := integral_select ha (table ν z ℓ H f a) _ hz
  refine ⟨hi, he.trans ?_⟩
  rw [Finset.sum_product, smearedMoment, tsum_eq_sum (s := D)]
  · exact Finset.sum_congr rfl fun x _ => (fixed_site ν z ℓ ha H S hS x).symm
  · intro x hx
    simp [hD x hx, contract]

end StressTensor.Agreement
end
