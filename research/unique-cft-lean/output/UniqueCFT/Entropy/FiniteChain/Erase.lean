module

public import UniqueCFT.Entropy.FiniteChain.Score
public import UniqueCFT.Entropy.WordProduct

/-! Algebraic properties of averaging over a matrix factor. All identities
are on the given Hilbert space, with no choice of tensor splitting. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n)
    {X Y : H →L[ℂ] H}

theorem erase_eq_coefficients (X : H →L[ℂ] H) :
    e.erase X = (n : ℂ)⁻¹ • ∑ j, e.coefficient X j j := by
  rw [erase, Finset.sum_comm]
  rfl

theorem erase_mem (hn : n ≠ 0) (hfp : Apart F P) (hx : X ∈ join F P) :
    e.erase X ∈ P := by
  rw [e.erase_eq_coefficients]
  exact P.toStarSubalgebra.smul_mem
    (sum_mem fun i _ => e.coefficient_in_partner hfp hn hx i i) _

theorem erase_commutes (X : H →L[ℂ] H) : e.erase X ∈ F.commutant := by
  rw [e.erase_eq_coefficients]
  exact F.commutant.toStarSubalgebra.smul_mem
    (sum_mem fun i _ => e.coefficient_commutes X i i) _

theorem erase_star (X : H →L[ℂ] H) : e.erase (star X) = star (e.erase X) := by
  simp only [erase, star_smul, star_inv₀, star_natCast, star_sum, star_mul, e.unit_star, mul_assoc]

theorem erase_sub (X Y : H →L[ℂ] H) : e.erase (X-Y) = e.erase X - e.erase Y := by
  simp only [erase, mul_sub, sub_mul, Finset.sum_sub_distrib, smul_sub]

theorem erase_mul (X : H →L[ℂ] H) (hy : Y ∈ F.commutant) :
    e.erase (X*Y) = e.erase X * Y := by
  have h (i j : Fin n) := VonNeumannAlgebra.mem_commutant_iff.mp hy _ (e.unit_mem i j)
  simp only [erase, smul_mul_assoc, Finset.sum_mul, mul_assoc, h]

theorem mul_erase (hx : X ∈ F.commutant) (Y : H →L[ℂ] H) :
    e.erase (X*Y) = X * e.erase Y := by
  have h (i j : Fin n) := VonNeumannAlgebra.mem_commutant_iff.mp hx _ (e.unit_mem i j)
  simp only [erase, mul_smul_comm, Finset.mul_sum, ← mul_assoc, h]

theorem erase_one (hn : n ≠ 0) : e.erase 1 = 1 := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [erase_eq_coefficients]
  have he (i : Fin n) : e.coefficient 1 i i = 1 := by
    simp only [coefficient, mul_one, e.unit_mul, ite_true, e.sum_diag]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ h _

theorem erase_fixed (hn : n ≠ 0) (hx : X ∈ F.commutant) : e.erase X = X := by
  simpa only [one_mul, e.erase_one hn] using e.erase_mul 1 hx

theorem average_nonneg (ρ : Form H) (hρ : ∀ X, 0 ≤ (ρ (star X * X)).re) (X : H →L[ℂ] H) :
    0 ≤ (e.average ρ (star X * X)).re := by
  rw [average_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simpa only [star_mul, e.unit_star, mul_assoc] using hρ (X * e.unit j i)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
