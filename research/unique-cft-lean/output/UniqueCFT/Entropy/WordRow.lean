module

public import UniqueCFT.Entropy.WordFinite

/-!
# Marginal rows and the product reference

For a diagonal matrix chart on the first factor, each row of the
vacuum correlation is represented by a finite tensor. The same tensor
works for every partner in the commutant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart A n)

theorem expect_unit (h : e.spectrum.Diagonal Ω) (i j : Fin n) :
    expect Ω (e.unit i j) = if i = j then (e.spectrum.weights Ω i : ℂ) else 0 := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (e.ray i).expect_eq Ω
  · rw [ite_eq_right he]
    have hs := h.cycle i (e.unit_mem i j)
    change expect Ω (e.unit i i * e.unit i j) = expect Ω (e.unit i j * e.unit i i) at hs
    rwa [e.unit_mul, ite_eq_left rfl, e.unit_mul, ite_eq_right (Ne.symm he), map_zero] at hs

theorem row_coeff (h : e.spectrum.Diagonal Ω) {a : H →L[ℂ] H}
    (ha : a ∈ A) (i : Fin n) :
    ∑ j, expect Ω (a * e.unit j i) • e.unit i j =
      (e.spectrum.weights Ω i : ℂ) • (e.unit i i * a) := by
  have he (j : Fin n) : expect Ω (a * e.unit j i) • e.unit i j =
      (e.spectrum.weights Ω i : ℂ) • (e.unit i i * a * e.unit j j) := by
    have hw := h.right i (mul_mem ha (e.unit_mem j i))
    change expect Ω (a * e.unit j i * e.unit i i) = _ at hw
    rw [mul_assoc, e.unit_mul, ite_eq_left rfl] at hw
    have hc := (e.spectrum.ray i).compress (mul_mem ha (e.unit_mem j i))
    change e.unit i i * (a * e.unit j i) * e.unit i i =
      (e.spectrum.ray i).coeff _ • e.unit i i at hc
    rw [mul_assoc, mul_assoc a, e.unit_mul, ite_eq_left rfl] at hc
    have hz := congrArg (fun b : H →L[ℂ] H => b * e.unit i j) hc
    rw [← mul_assoc (e.unit i i), mul_assoc, e.unit_mul, ite_eq_left rfl,
      smul_mul_assoc, e.unit_mul, ite_eq_left rfl] at hz
    rw [hw, hz, smul_smul]
  simp only [he, ← Finset.smul_sum, ← Finset.mul_sum, e.sum_diag, mul_one]

def row (Ω : H) (i : Fin n) : H ⊗[ℂ] H :=
  ∑ j, e.unit j i Ω ⊗ₜ[ℂ] e.unit i j Ω

theorem row_inner (h : e.spectrum.Diagonal Ω) (hab : Apart A B)
    (u : Trial A B) (i : Fin n) :
    inner ℂ (u.reference Ω) (e.row Ω i) =
      (e.spectrum.weights Ω i : ℂ) * inner ℂ (e.unit i i Ω) (u.joint Ω) := by
  rw [Trial.reference, sum_inner, Trial.joint, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let a := u.left k
  let b := u.right k
  have h₁ := congrArg (fun z : H →L[ℂ] H => expect Ω (z*b))
    (e.row_coeff h (u.mem_left k) i)
  rw [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul] at h₁
  change _ = (e.spectrum.weights Ω i : ℂ) * inner ℂ (e.unit i i Ω) (a (b Ω))
  have he : inner ℂ (e.unit i i Ω) (a (b Ω)) = expect Ω (e.unit i i * a * b) := by
    rw [mul_assoc, ← e.unit_star i i, expect_star_mul, mul_apply_eq_comp, e.unit_star]
  rw [he, ← h₁, row, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp (hab (e.unit_mem i j)) b (u.mem_right k)
  rw [TensorProduct.inner_tmul, smul_mul_assoc, map_smul, smul_eq_mul, ← hc]
  exact congrArg₂ (· * ·)
    (ContinuousLinearMap.adjoint_inner_left a (e.unit j i Ω) Ω)
    (ContinuousLinearMap.adjoint_inner_left b (e.unit i j Ω) Ω)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
