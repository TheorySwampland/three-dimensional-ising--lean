module

public import UniqueCFT.Conformal.Infinitesimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Derivative of the scalar conformal weight along a parameter ray.
The finite-product lemma also covers the empty configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation

/-- A finite product of solutions to scalar first-order equations has the
sum of their relative rates. This form also allows zeros of the factors. -/
theorem hasDerivAt_prod_of_relative {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (r : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (r i * f i t) t) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u) ((∑ i ∈ s, r i) * ∏ i ∈ s, f i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have h := hf i (Finset.mem_insert_self i s)
    have hg := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (h.mul hg).congr_deriv (by ring)

/-- Along this ray the denominator is a quadratic polynomial. -/
theorem specialDenom_ray (b x : Point 2) (t : ℝ) :
    specialDenom (t • b) x =
      1 - 2 * (t * (b ⬝ᵥ x)) + t ^ 2 * (sqLength b * sqLength x) := by
  simp only [specialDenom, sqLength, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The action of the vector field on the inverse length factor. -/
theorem hasDerivAt_specialDenom {b x : Point 2} {t : ℝ}
    (h : 0 < specialDenom (t • b) x) :
    HasDerivAt (fun u : ℝ => specialDenom (u • b) x)
      (-2 * (b ⬝ᵥ specialMap (t • b) x) * specialDenom (t • b) x) t := by
  have hid := hasDerivAt_id' t
  have hp := ((hasDerivAt_const t (1 : ℝ)).sub
    ((hid.mul_const (b ⬝ᵥ x)).const_mul 2)).add
      ((hid.pow 2).mul_const (sqLength b * sqLength x))
  rw [show (fun u : ℝ => specialDenom (u • b) x) =
      fun u => 1 - 2 * (u * (b ⬝ᵥ x)) + u ^ 2 * (sqLength b * sqLength x)
      from funext (specialDenom_ray b x)]
  apply hp.congr_deriv
  simp only [specialMap, dotProduct_smul, dotProduct_sub, smul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, sqLength]
  field_simp
  ring

/-- Derivative of one weight cancelling the corresponding insertion term
in the Ward identity. -/
theorem hasDerivAt_specialWeight (Δ : ℝ) {b x : Point 2} {t : ℝ}
    (h : 0 < specialDenom (t • b) x) :
    HasDerivAt (fun u : ℝ => specialDenom (u • b) x ^ (-Δ))
      (2 * Δ * (b ⬝ᵥ specialMap (t • b) x) * specialDenom (t • b) x ^ (-Δ)) t := by
  apply ((hasDerivAt_specialDenom h).rpow_const (p := -Δ) (Or.inl h.ne')).congr_deriv
  rw [Real.rpow_sub_one h.ne']
  field_simp

/-- The product of inverse conformal weights has one logarithmic derivative
term for each insertion. -/
theorem hasDerivAt_specialWeight_prod {n : ℕ} (Δ : ℝ) {b : Point 2} {x : Config 2 n}
    {t : ℝ} (h : ∀ i, 0 < specialDenom (t • b) (x i)) :
    HasDerivAt (fun u : ℝ => ∏ i, specialDenom (u • b) (x i) ^ (-Δ))
      ((2 * Δ * ∑ i, b ⬝ᵥ specialMap (t • b) (x i)) *
        ∏ i, specialDenom (t • b) (x i) ^ (-Δ)) t := by
  rw [Finset.mul_sum]
  exact hasDerivAt_prod_of_relative Finset.univ
    (fun i u => specialDenom (u • b) (x i) ^ (-Δ))
    (fun i => 2 * Δ * (b ⬝ᵥ specialMap (t • b) (x i))) t
    (fun i _ => hasDerivAt_specialWeight Δ (h i))

end UniqueCFT
end
