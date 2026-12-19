module

public import StressTensor.IsingIII.RealTime.Schur.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Schur's test on two arbitrary finite sets of positive-energy bands.
Cauchy–Schwarz is applied once on the product, with half the kernel
weight on either side. No cutoff appears in the resulting constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

theorem kernel_bilinear (s t : Finset ℕ) (x y : ℕ → ℝ) :
    ∑ i ∈ s, ∑ l ∈ t, kernel i l * (x i * y l) ≤
      mass * Real.sqrt (∑ i ∈ s, (x i)^2) * Real.sqrt (∑ l ∈ t, (y l)^2) := by
  let a (p : ℕ × ℕ) := Real.sqrt (kernel p.1 p.2) * x p.1
  let b (p : ℕ × ℕ) := Real.sqrt (kernel p.1 p.2) * y p.2
  have h (i l : ℕ) : kernel i l * (x i * y l) = a (i,l) * b (i,l) := by
    unfold a b
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (kernel_pos i l).le]
  have ha : ∑ p ∈ s ×ˢ t, (a p)^2 ≤ mass * ∑ i ∈ s, (x i)^2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [a, mul_pow, Real.sq_sqrt (kernel_pos _ _).le, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row_sum i t) (sq_nonneg _)
  have hb : ∑ p ∈ s ×ˢ t, (b p)^2 ≤ mass * ∑ l ∈ t, (y l)^2 := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [b, mul_pow, Real.sq_sqrt (kernel_pos _ _).le, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col_sum l s) (sq_nonneg _)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ t) a b
  rw [Finset.sum_product] at hc
  simp_rw [h]
  refine hc.trans ((mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul mass_pos.le, Real.sqrt_mul mass_pos.le, mul_mul_mul_comm, ← sq,
    Real.sq_sqrt mass_pos.le, mul_assoc]

theorem entry (m i l : ℕ) {K x y v : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : v ≤ K * growth i l / gap i l ^ (m + 5) * x * y) :
    weight m i * v ≤ 8 * K * (kernel i l * (x * (weight (m + 3) l * y))) := by
  refine (mul_le_mul_of_nonneg_left hv (weight_pos _ _).le).trans ?_
  calc
    _ = K * x * y * (weight m i * growth i l / gap i l ^ (m + 5)) := by ring
    _ ≤ K * x * y * (8 * weight (m + 3) l / gap i l ^ 2) :=
      mul_le_mul_of_nonneg_left (weighted m i l) (by positivity)
    _ = _ := by unfold kernel; ring

variable {E : Type*} [SeminormedAddCommGroup E]
    {m : ℕ} {K : ℝ} {x y : ℕ → ℝ} {F : ℕ → ℕ → E}

/-- Finite energy-band form with exactly three additional input powers. -/
theorem rectangular (s t : Finset ℕ) (hK : 0 ≤ K)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ l ∈ t, 0 ≤ y l)
    (hF : ∀ i ∈ s, ∀ l ∈ t, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * x i * y l) :
    ∑ i ∈ s, ∑ l ∈ t, weight m i * ‖F i l‖ ≤
      cost * K * Real.sqrt (∑ i ∈ s, (x i)^2) *
        Real.sqrt (∑ l ∈ t, (weight (m + 3) l * y l)^2) := by
  let z := fun l => weight (m + 3) l * y l
  calc
    _ ≤ 8 * K * ∑ i ∈ s, ∑ l ∈ t, kernel i l * (x i * z l) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
      exact entry m i l hK (hx i hi) (hy l hl) (hF i hi l hl)
    _ ≤ 8 * K * (mass * Real.sqrt (∑ i ∈ s, (x i)^2) * Real.sqrt (∑ l ∈ t, (z l)^2)) :=
      mul_le_mul_of_nonneg_left (kernel_bilinear s t x z) (by positivity)
    _ = _ := by unfold cost z; ring

/-- Nonrectangular finite sections are controlled by the two projected
index sets. The estimate does not require nested output and input cutoffs. -/
theorem finite (s : Finset (ℕ × ℕ)) (hK : 0 ≤ K)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ l, 0 ≤ y l)
    (hF : ∀ i l, ‖F i l‖ ≤ K * growth i l / gap i l ^ (m + 5) * x i * y l) :
    ∑ p ∈ s, weight m p.1 * ‖F p.1 p.2‖ ≤
      cost * K * Real.sqrt (∑ i ∈ s.image Prod.fst, (x i)^2) *
        Real.sqrt (∑ l ∈ s.image Prod.snd, (weight (m + 3) l * y l)^2) := by
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun _ hp => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (weight_pos _ _).le (norm_nonneg _))).trans ?_
  rw [Finset.sum_product]
  exact rectangular _ _ hK (fun i _ => hx i) (fun l _ => hy l) (fun i _ l _ => hF i l)

end StressTensor.IsingIII.RealTime.Schur
end
