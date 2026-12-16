module

public import UniqueCFT.Entropy.WordSpectrum

/-! Transition weights between minimal projections. Their row and column
sums are both vector-state probabilities. The product reference has
positive mass on the support of these weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Spectrum

variable {R : Spectrum A ι} (S : Spectrum A κ)

def overlap (R : Spectrum A ι) (S : Spectrum A κ) (Ω : H) (i : ι) (j : κ) : ℝ :=
  ‖(S.ray j).p ((R.ray i).p Ω)‖ ^ 2

theorem Diagonal.overlap_eq (h : R.Diagonal Ω) (i : ι) (j : κ) :
    expect Ω ((R.ray i).p * (S.ray j).p) = (R.overlap S Ω i j : ℂ) := by
  let p := (R.ray i).p
  let q := (S.ray j).p
  have hp : star p = p := (R.ray i).self
  have hq : star q = q := (S.ray j).self
  have h₁ : p*p = p := (R.ray i).idem
  have h₂ : q*q = q := (S.ray j).idem
  have he := h.cycle i (mul_mem (R.ray i).mem (S.ray j).mem)
  change expect Ω (p * (p*q)) = expect Ω (p*q*p) at he
  rw [← mul_assoc, h₁] at he
  have ha := expect_star_mul Ω (q*p) (q*p)
  rw [star_mul, hp, hq, ← mul_assoc, mul_assoc p q q, h₂, inner_self_eq_norm_sq_to_K,
    mul_apply_eq_comp] at ha
  exact he.trans (ha.trans (by simp [overlap, p, q]))

theorem Diagonal.row (h : R.Diagonal Ω) (i : ι) :
    ∑ j, R.overlap S Ω i j = R.weights Ω i := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← h.overlap_eq S, ← map_sum, ← Finset.mul_sum, S.total, mul_one,
    weights, Ray.expect_eq]

theorem Diagonal.column (h : R.Diagonal Ω) (j : κ) :
    ∑ i, R.overlap S Ω i j = S.weights Ω j := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← h.overlap_eq S, ← map_sum, ← Finset.sum_mul, R.total, one_mul,
    weights, Ray.expect_eq]

theorem Diagonal.positive (h : R.Diagonal Ω) {i : ι} {j : κ}
    (he : R.overlap S Ω i j ≠ 0) : 0 < R.weights Ω i ∧ 0 < S.weights Ω j := by
  classical
  have hp : 0 < R.overlap S Ω i j := lt_of_le_of_ne (sq_nonneg _) he.symm
  constructor
  · rw [← h.row S i]
    exact hp.trans_le (Finset.single_le_sum (f := fun k => R.overlap S Ω i k)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  · rw [← h.column S j]
    exact hp.trans_le (Finset.single_le_sum (f := fun k => R.overlap S Ω k j)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem product_positive (R : Spectrum A ι) (S : Spectrum B κ)
    (hf : Factor A) (hab : Apart A B) (z : ι × κ)
    (he : 0 < (R.product S hf hab).weights Ω z) : 0 < R.independent S Ω z := by
  have hp : ((R.ray z.1).p * (S.ray z.2).p) Ω ≠ 0 := by
    exact mt ((Ray.weight_zero_iff ((R.product S hf hab).ray z) Ω).mpr) he.ne'
  have hr : (R.ray z.1).p Ω ≠ 0 := by
    intro h
    rw [VonNeumannAlgebra.mem_commutant_iff.mp (hab.symm (S.ray z.2).mem) _ (R.ray z.1).mem,
      mul_apply_eq_comp, h, map_zero] at hp
    exact hp rfl
  have hs : (S.ray z.2).p Ω ≠ 0 := by
    intro h
    rw [mul_apply_eq_comp, h, map_zero] at hp
    exact hp rfl
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs))

end Spectrum
end UniqueCFT.Entropy.PulseWord.Algebra
end
