module

public import StressTensor.Affine.Replica.Overlap

/-! Only the endpoint of the predictor chain is tested for spatial
regularity. Sites whose blocks cross a mask boundary pay the uniform
pointwise estimate, weighted by their total count. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D
open scoped RealInnerProductSpace

variable {D : Finset Site} {κ : Type} [DecidableEq κ]
    {π : ↥D → κ} {b : Site → ℝ} {bad : Finset ↥D}
    {Ω : Type*} {H : ↥D → Ω → ℝ} {d r η V ρ : ℝ}

theorem high_regular (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hgood : ∀ i j, π i = π j → i ∉ bad → b i.val = b j.val)
    (hregular : ∀ i j, π i = π j → ∀ ω, |H i ω - H j ω| ≤ η * r)
    (ω : Ω) (i : ↥D) (hi : i ∉ bad) :
    |high π b H ω i| ≤ Real.sqrt d * (η * r) := by
  refine high_oscillation π b H ω i fun j hj => ?_
  rw [← hgood i j hj.symm hi, ← mul_sub, abs_mul]
  exact mul_le_mul (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hb _ i.property))
    (hregular i j hj.symm ω) (abs_nonneg _) (Real.sqrt_nonneg _)

theorem terminal_overlap (hd : 0 ≤ d) (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hgood : ∀ i j, π i = π j → i ∉ bad → b i.val = b j.val)
    (hH : ∀ i ω, |H i ω| ≤ r)
    (hregular : ∀ i j, π i = π j → ∀ ω, |H i ω - H j ω| ≤ η * r)
    (hV : (D.card : ℝ) ≤ V) (hbad : (bad.card : ℝ) ≤ ρ * V)
    (z : Ω × Ω) : |overlap π b H z| ≤ V * d * r ^ 2 * (η ^ 2 + 4 * ρ) := by
  let a := (Real.sqrt d * (η * r)) ^ 2
  let c := (2 * Real.sqrt d * r) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  unfold overlap
  rw [PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : ↥D, (a + if i ∈ bad then c else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.inner_apply, abs_mul]
      by_cases hi : i ∈ bad
      · rw [ite_eq_left hi]
        exact le_add_of_nonneg_of_le ha (by
          rw [show c = _ * _ from sq _]
          exact mul_le_mul (high_bound π hb hH _ _) (high_bound π hb hH _ _) (abs_nonneg _)
            ((abs_nonneg _).trans (high_bound π hb hH z.1 i)))
      rw [ite_eq_right hi, add_zero, show a = _ * _ from sq _]
      exact mul_le_mul (high_regular hb hgood hregular _ i hi) (high_regular hb hgood hregular _ i hi)
        (abs_nonneg _) ((abs_nonneg _).trans (high_regular hb hgood hregular z.1 i hi))
    _ = (D.card : ℝ) * a + (bad.card : ℝ) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp
    _ ≤ V * a + ρ * V * c := add_le_add
      (mul_le_mul_of_nonneg_right hV ha) (mul_le_mul_of_nonneg_right hbad hc)
    _ = _ := by
      simp only [a, c, mul_pow, Real.sq_sqrt hd]
      ring

end StressTensor.Affine.Replica
end
