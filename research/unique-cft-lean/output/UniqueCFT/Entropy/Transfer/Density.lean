module

public import UniqueCFT.Entropy.Transfer.Identification
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Normalization and the two uniform bounds on the limiting likelihood ratio. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter MeasureTheory Mixing
open scoped Topology

variable {Ω A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype A] [Fintype B] {T : A → B → ℝ} {C : ℝ}

/-- The likelihood ratio is bounded below on the product law. Null cells
need no positive lower bound. -/
theorem Draw.density_bounds (D : Draw μ T) (hp : ∀ a b, 0 ≤ T a b)
    (h1 : (∑ a, ∑ b, T a b) = 1) (hC : 0 ≤ C) (ht : CrossRatioBound T C) :
    ∀ᵐ ω ∂μ, 1 ≤ C * (D.lift (density T)) ω ∧ |(D.lift (density T)) ω| ≤ C := by
  let gap := fun a b => max (1 - C * density T a b) 0
  have hz : (∫ ω, gap (D.left ω) (D.right ω) ∂μ) = 0 := by
    rw [D.integral gap]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← mul_assoc, mul_comm (col T b)]
    rcases (mul_nonneg (row_nonneg hp a) (col_nonneg hp b)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    have hh := ht.entry_lower a b
    rw [h1, mul_one] at hh
    have he : 1 ≤ C * density T a b := by
      rw [density, ← mul_div_assoc, le_div_iff₀ h, one_mul]
      exact hh
    rw [show gap a b = 0 from max_eq_right (sub_nonpos.mpr he), mul_zero]
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun ω => le_max_right (1 - C * density T (D.left ω) (D.right ω)) 0)
    ((D.mem gap).integrable (by norm_num))).mp hz
  filter_upwards [ha, D.lift_ae (density T)] with ω h hω
  rw [hω]
  refine ⟨sub_nonpos.mp ?_, density_abs_le hp h1 hC ht _ _⟩
  exact (le_max_left _ (0 : ℝ)).trans h.le

variable {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    {S : ∀ n, X n → Y n → ℝ} {K : Lp ℝ 2 μ}

structure DensityLimit (D : ∀ n, Draw μ (S n)) (C : ℝ) (K : Lp ℝ 2 μ) : Prop where
  strong : Tendsto (fun n => (D n).lift (density (S n))) atTop (𝓝 K)
  bounds : ∀ᵐ ω ∂μ, 1 ≤ C * K ω ∧ |K ω| ≤ C
  normalized : (∫ ω, K ω ∂μ) = 1

theorem Draw.limit_of_strong (D : ∀ n, Draw μ (S n)) (hp : ∀ n a b, 0 ≤ S n a b)
    (h1 : ∀ n, (∑ a, ∑ b, S n a b) = 1) (hC : 0 ≤ C)
    (ht : ∀ᶠ n in atTop, CrossRatioBound (S n) C)
    (hk : Tendsto (fun n => (D n).lift (density (S n))) atTop (𝓝 K)) :
    DensityLimit D C K := by
  refine ⟨hk, ?_, ?_⟩
  · obtain ⟨φ, hφ, hv⟩ := (tendstoInMeasure_of_tendsto_Lp hk).exists_seq_tendsto_ae
    have he : ∀ᵐ ω ∂μ, ∀ n, CrossRatioBound (S n) C →
        1 ≤ C * (D n).lift (density (S n)) ω ∧ |(D n).lift (density (S n)) ω| ≤ C := by
      rw [ae_all_iff]
      intro n
      by_cases h : CrossRatioBound (S n) C
      · exact ((D n).density_bounds (hp n) (h1 n) hC h).mono fun _ hω _ => hω
      · exact ae_of_all _ fun _ he => (h he).elim
    filter_upwards [hv, he] with ω hω heω
    have hu := (hφ.tendsto_atTop.eventually ht).mono fun i hi => heω _ hi
    exact ⟨ge_of_tendsto (hω.const_mul C) (hu.mono fun _ hi => hi.1),
      le_of_tendsto hω.abs (hu.mono fun _ hi => hi.2)⟩
  · let F : ∀ n, X n → Y n → ℝ := fun _ _ _ => 1
    let Z := (D 0).lift (F 0)
    have hf : Tendsto (fun n => (D n).lift (F n)) atTop (𝓝 Z) :=
      tendsto_const_nhds.congr (fun _ => rfl)
    have hl := Draw.tendsto_joint D hp hk F hf
    have hz : (∫ ω, K ω * Z ω ∂μ) = ∫ ω, K ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(D 0).lift_ae (F 0)] with ω hω
      change K ω * (D 0).lift (F 0) ω = _
      rw [hω]
      exact mul_one _
    rw [hz] at hl
    exact tendsto_nhds_unique hl
      (tendsto_const_nhds.congr fun n => by simp [F, h1])

end UniqueCFT.Entropy.Transfer
end
