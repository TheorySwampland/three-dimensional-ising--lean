module

public import UniqueCFT.Entropy.WordRow

/-!
# A test against the full commutant

The matrix coefficients of the vacuum rank-one operator belong to the
finite factor's commutant. A real multiple of each row of this operator
provides a test with explicitly known vectors in both representations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open scoped TensorProduct
open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart A n)

theorem coefficient_star (x : H →L[ℂ] H) (i j : Fin n) :
    star (e.coefficient x i j) = e.coefficient (star x) j i := by
  simp only [coefficient, star_sum, star_mul, e.unit_star, mul_assoc]

theorem vacuum_coefficient (hd : e.spectrum.Diagonal Ω) (i j : Fin n) :
    (star (e.coefficient (rankOne ℂ Ω Ω) i j)) Ω =
      (e.spectrum.weights Ω i : ℂ) • e.unit i j Ω := by
  rw [e.coefficient_star, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
    coefficient, sum_apply, Finset.sum_eq_single i]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply, map_smul,
      ← expect_apply, e.expect_unit hd, ite_eq_left rfl]
  · intro k _ hk
    rw [mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply, ← expect_apply,
      e.expect_unit hd, ite_eq_right (Ne.symm hk), zero_smul, map_zero]
  · simp

def pureTest (Ω : H) (w : Fin n → ℝ) : Trial A A.commutant :=
  let k : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  ⟨n*n, fun i => (w (k i).1 : ℂ) • e.unit (k i).1 (k i).2,
    fun i => e.coefficient (rankOne ℂ Ω Ω) (k i).1 (k i).2,
    fun _ => A.toStarSubalgebra.smul_mem (e.unit_mem _ _) _,
    fun _ => e.coefficient_commutes _ _ _⟩

theorem pureTest_joint (hΩ : ‖Ω‖ = 1) (w : Fin n → ℝ) :
    (e.pureTest Ω w).joint Ω = ∑ i, (w i : ℂ) • e.unit i i Ω := by
  let k : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let R := rankOne ℂ Ω Ω
  have hr : R Ω = Ω := by simp [R, rankOne_apply, inner_self_eq_norm_sq_to_K, hΩ]
  rw [← Trial.operator_apply]
  change (∑ t, (w (k t).1 : ℂ) • e.unit (k t).1 (k t).2 * e.coefficient R (k t).1 (k t).2) Ω = _
  rw [k.sum_comp (fun z => (w z.1 : ℂ) • e.unit z.1 z.2 * e.coefficient R z.1 z.2),
    Fintype.sum_prod_type]
  simp only [smul_mul_assoc, e.unit_coefficient, ← Finset.smul_sum, ← Finset.mul_sum,
    e.sum_diag, mul_one, sum_apply, smul_apply, mul_apply_eq_comp, hr]

theorem pureTest_reference (hd : e.spectrum.Diagonal Ω) (w : Fin n → ℝ) :
    (e.pureTest Ω w).reference Ω =
      ∑ i, ((w i : ℂ) * (e.spectrum.weights Ω i : ℂ)) • e.row Ω i := by
  let k : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let R := rankOne ℂ Ω Ω
  let f (z : Fin n × Fin n) :=
    (star ((w z.1 : ℂ) • e.unit z.1 z.2)) Ω ⊗ₜ[ℂ] (star (e.coefficient R z.1 z.2)) Ω
  change (∑ t, f (k t)) = _
  rw [k.sum_comp f, Fintype.sum_prod_type]
  simp only [f, R, star_smul, Complex.star_def, Complex.conj_ofReal, e.unit_star,
    smul_apply, e.vacuum_coefficient hd, TensorProduct.smul_tmul_smul, row, Finset.smul_sum]

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
