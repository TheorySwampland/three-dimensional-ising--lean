module

public import UniqueCFT.Entropy.WordRayProduct
import Mathlib.Tactic.Ring

/-! Finite spectral families and product reference states. Only the
projections are used below, so there is no choice of eigenvector phases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Spectrum (A : VonNeumannAlgebra H) (ι : Type*) [Fintype ι] where
  ray : ι → Ray A
  total : ∑ i, (ray i).p = 1
  orth : ∀ i j, i ≠ j → (ray i).p * (ray j).p = 0

namespace Spectrum

variable (R : Spectrum A ι) (S : Spectrum B κ)

def weights (Ω : H) (i : ι) : ℝ := (R.ray i).weight Ω

def mix (w : ι → ℝ) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  ∑ i, (w i : ℂ) • (R.ray i).coeff

theorem mix_apply (w : ι → ℝ) (x : H →L[ℂ] H) :
    R.mix w x = ∑ i, (w i : ℂ) * (R.ray i).coeff x := by
  simp [mix]

theorem orth_vector (i j : ι) (h : i ≠ j) : (R.ray i).p (R.ray j).vector = 0 := by
  have e := DFunLike.congr_fun (R.orth i j h) (R.ray j).vector
  rwa [mul_apply_eq_comp, Ray.fixed] at e

theorem mix_left (w : ι → ℝ) (i : ι) (x : H →L[ℂ] H) :
    R.mix w ((R.ray i).p * x) = (w i : ℂ) * (R.ray i).coeff x := by
  classical
  rw [mix_apply, Finset.sum_eq_single i]
  · rw [Ray.coeff_left]
  · intro j _ hj
    rw [Ray.coeff, ← (R.ray i).self, expect_star_mul, R.orth_vector i j hj.symm,
      inner_zero_left, mul_zero]
  · simp

theorem mix_right (w : ι → ℝ) (i : ι) (x : H →L[ℂ] H) :
    R.mix w (x * (R.ray i).p) = (w i : ℂ) * (R.ray i).coeff x := by
  classical
  rw [mix_apply, Finset.sum_eq_single i]
  · rw [Ray.coeff_right]
  · intro j _ hj
    rw [Ray.coeff, expect_apply, mul_apply_eq_comp, R.orth_vector i j hj.symm,
      map_zero, inner_zero_right, mul_zero]
  · simp

def Diagonal (Ω : H) : Prop := ∀ a ∈ A, expect Ω a = R.mix (R.weights Ω) a

theorem Diagonal.left {R : Spectrum A ι} (h : R.Diagonal Ω) (i : ι)
    {a : H →L[ℂ] H} (ha : a ∈ A) :
    expect Ω ((R.ray i).p * a) = (R.weights Ω i : ℂ) * (R.ray i).coeff a := by
  rw [h _ (mul_mem (R.ray i).mem ha), R.mix_left]

theorem Diagonal.right {R : Spectrum A ι} (h : R.Diagonal Ω) (i : ι)
    {a : H →L[ℂ] H} (ha : a ∈ A) :
    expect Ω (a * (R.ray i).p) = (R.weights Ω i : ℂ) * (R.ray i).coeff a := by
  rw [h _ (mul_mem ha (R.ray i).mem), R.mix_right]

theorem Diagonal.cycle {R : Spectrum A ι} (h : R.Diagonal Ω) (i : ι)
    {a : H →L[ℂ] H} (ha : a ∈ A) :
    expect Ω ((R.ray i).p * a) = expect Ω (a * (R.ray i).p) :=
  (h.left i ha).trans (h.right i ha).symm

theorem sum_weights (hΩ : ‖Ω‖ = 1) : ∑ i, R.weights Ω i = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, weights, ← Ray.expect_eq, ← map_sum, R.total]
  simp [expect_apply, inner_self_eq_norm_sq_to_K, hΩ]

def product (hA : Factor A) (hab : Apart A B) : Spectrum (join A B) (ι × κ) where
  ray z := (R.ray z.1).product (S.ray z.2) hA hab
  total := by
    change ∑ z : ι × κ, (R.ray z.1).p * (S.ray z.2).p = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, S.total, mul_one, R.total]
  orth := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (R.ray i).p * (S.ray j).p * ((R.ray k).p * (S.ray l).p) = 0
    rw [hab.interchange (R.ray k).mem (S.ray j).mem]
    by_cases hi : i = k
    · have hj : j ≠ l := fun e => h (Prod.ext hi e)
      rw [S.orth j l hj, mul_zero]
    · rw [R.orth i k hi, zero_mul]

def independent (Ω : H) (z : ι × κ) : ℝ := R.weights Ω z.1 * S.weights Ω z.2

theorem product_mix (hA : Factor A) (hab : Apart A B)
    (hr : R.Diagonal Ω) (hs : S.Diagonal Ω) {a b : H →L[ℂ] H} (ha : a ∈ A) (hb : b ∈ B) :
    (R.product S hA hab).mix (R.independent S Ω) (a*b) = expect Ω a * expect Ω b := by
  rw [hr _ ha, hs _ hb, mix_apply, mix_apply, mix_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((R.weights Ω i * S.weights Ω j : ℝ) : ℂ) *
    ((R.ray i).product (S.ray j) hA hab).coeff (a*b) = _
  rw [Ray.product_coeff _ _ hA hab ha hb, Complex.ofReal_mul]
  ring

end Spectrum
end UniqueCFT.Entropy.PulseWord.Algebra
end
