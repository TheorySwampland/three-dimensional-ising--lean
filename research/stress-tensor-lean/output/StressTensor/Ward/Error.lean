module

public import StressTensor.Ward.Telescope
import Mathlib.Algebra.Order.Chebyshev

/-! The square error of replacing all the magnetic coefficients is
quadratic in their relative square-mean error, at every finite mesh. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Report.Response (arm arm_pos)

variable {m : ℕ}

theorem slot_product (i : Fin m) (B ε t : ℝ) :
    (∏ j : Fin m, (if j = i then ε * B else B) * t) = ε * (B*t)^m := by
  have h (j : Fin m) :
      (if j = i then ε * B else B) * t = (if j = i then ε else 1) * (B*t) := by
    by_cases hj : j=i <;> simp [hj,mul_assoc]
  simp only [h,Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_ite_eq', Finset.mem_univ, ite_true, mul_pow]

theorem sample_error (ν : CriticalState) (m : ℕ) :
    ∃ C > 0, ∀ s n : ℕ, 0 < s → s ≤ n → ∀ D ⊆ box n,
      ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ v w : Fin m → Site → ℝ,
        (∀ i, Budget n D (v i) B) → (∀ i, Budget n D (w i) B) →
        (∀ i, Budget n D (v i - w i) (ε*B)) →
          (∫ x, (sample D (Affine.strength ν s) v x -
            sample D (Affine.strength ν s) w x)^2 ∂Affine.law ν D) ≤
            C * ε^2 * (B * (n:ℝ)^3 * arm ν n)^(2*m) := by
  obtain ⟨C,hC,hc⟩ := sample_power ν m 1 (by decide)
  refine ⟨max 1 ((m:ℝ)^2 * C),lt_max_of_lt_left zero_lt_one,fun s n hs hsn D hd B ε hB hε v w
    hv hw he => ?_⟩
  let b := Affine.strength ν s
  let F (i : Fin m) := sample D b (changed v w i)
  let R := B * (n:ℝ)^3 * arm ν n
  have hint (i : Fin m) : Integrable (fun x => F i x ^ 2) (Affine.law ν D) :=
    (sample_l2 ν D b _).integrable_sq
  have hslot (i : Fin m) :
      (∫ x, F i x ^ 2 ∂Affine.law ν D) ≤ C * (ε * R^m)^2 := by
    let u (j : Fin m) := if j = i then ε * B else B
    have hu (j : Fin m) : 0 < u j := by unfold u; split <;> positivity
    have hx (j : Fin m) : Budget n D (changed v w i j) (u j) := by
      by_cases e : j = i
      · simpa only [changed,u,ite_eq_left e] using he i
      simp only [changed,u,ite_eq_right e,blend]
      split
      · exact hv j
      exact hw j
    have ha := hc s n hs hsn D hd u hu _ hx
    have hp : (∏ j, u j * (n:ℝ)^3 * arm ν n) = ε * R^m := by
      simpa only [R,u,mul_assoc] using slot_product i B ε ((n:ℝ)^3 * arm ν n)
    simp only [Nat.mul_one,sq_abs,hp] at ha
    exact ha
  have hm (x : Affine.Sample D) :
      (sample D b v x - sample D b w x)^2 ≤ (m:ℝ) * ∑ i, (F i x)^2 := by
    rw [sample_difference]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => F i x))
  have hi := integrable_finsetSum Finset.univ fun i _ => hint i
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul (m:ℝ))
    (.of_forall hm)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hslot i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)).trans ?_
  have hq := arm_pos ν n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg ε)) (by positivity))
  unfold R
  rw [Nat.mul_comm 2 m, pow_mul]
  exact le_of_eq (by ring)

end StressTensor.Ward
end
