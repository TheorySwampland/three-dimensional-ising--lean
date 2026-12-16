module

public import UniqueCFT.Entropy.Transfer.Convergence
import Mathlib.Tactic.Ring

/-! The density limit tested against converging observations of the endpoint records. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {Ω A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype A] [Fintype B] {T : A → B → ℝ}

lemma col_row_density (hp : ∀ a b, 0 ≤ T a b) (a : A) (b : B) :
    col T b * (row T a * density T a b) = T a b := by
  rw [row_mul_density hp]
  rcases (col_nonneg hp b).eq_or_lt with he | h
  · have hle : T a b ≤ col T b :=
      Finset.single_le_sum (f := fun x => T x b) (fun i _ => hp i b) (Finset.mem_univ a)
    rw [← he, zero_mul, le_antisymm (hle.trans he.ge) (hp a b)]
  exact mul_div_cancel₀ _ h.ne'

theorem Draw.inner_density (D : Draw μ T) (hp : ∀ a b, 0 ≤ T a b) (F : A → B → ℝ) :
    ⟪D.lift (density T), D.lift F⟫ = ∑ a, ∑ b, T a b * F a b := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, density T (D.left ω) (D.right ω) * F (D.left ω) (D.right ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [D.lift_ae (density T), D.lift_ae F] with ω hk hf
      simp only [Real.inner_apply, hk, hf, mul_comm]
    _ = _ := by
      rw [D.integral (fun a b => density T a b * F a b), Finset.sum_comm (s := Finset.univ
        (α := A))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc (row _ _), ← mul_assoc (col _ _), col_row_density hp]

variable {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    {S : ∀ n, X n → Y n → ℝ} {K : Lp ℝ 2 μ}

/-- Testing the L² limit recovers the original joint law, even for varying
tests which only converge in mean square under the independent marginals. -/
theorem Draw.tendsto_joint (D : ∀ n, Draw μ (S n)) (hp : ∀ n a b, 0 ≤ S n a b)
    (hk : Tendsto (fun n => (D n).lift (density (S n))) atTop (𝓝 K))
    (F : ∀ n, X n → Y n → ℝ) {Z : Lp ℝ 2 μ}
    (hf : Tendsto (fun n => (D n).lift (F n)) atTop (𝓝 Z)) :
    Tendsto (fun n => ∑ a, ∑ b, S n a b * F n a b) atTop
      (𝓝 (∫ ω, K ω * Z ω ∂μ)) := by
  have he : ⟪K, Z⟫ = ∫ ω, K ω * Z ω ∂μ := by
    simp only [L2.inner_def, Real.inner_apply]
  rw [← he]
  exact (hk.inner hf).congr fun n => (D n).inner_density (hp n) (F n)

end UniqueCFT.Entropy.Transfer
end
