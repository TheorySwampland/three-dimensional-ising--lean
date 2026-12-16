module

public import UniqueCFT.Entropy.WordRow
import Mathlib.Tactic.Linarith

/-!
# The product reference as a sum over matrix rows

The second partner can be any commuting von Neumann algebra. In row
`i` the reference reads the vector functional averaged over the vectors
`Eᵢⱼ Ω` with all column indices `j`.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart F n)

def rowState (Ω : H) (i : Fin n) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  ∑ j, expect (e.unit i j Ω)

theorem row_corner {a : H →L[ℂ] H} (ha : a ∈ F) (i j : Fin n) :
    e.unit j i * a * e.unit i j = (e.spectrum.ray i).coeff a • e.unit j j := by
  obtain ⟨x, he⟩ := e.surjective ⟨a, ha⟩
  have hx : e.rep x = a := congrArg (fun z : F.toStarSubalgebra => z.val) he
  rw [← hx, e.corner, e.coeff]

theorem rowState_mul (Ω : H) (hfp : Apart F P) {a b : H →L[ℂ] H}
    (ha : a ∈ F) (hb : b ∈ P) (i : Fin n) :
    e.rowState Ω i (a*b) = (e.spectrum.ray i).coeff a * expect Ω b := by
  have he (j : Fin n) : expect (e.unit i j Ω) (a*b) =
      (e.spectrum.ray i).coeff a * expect Ω (e.unit j j * b) := by
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp (hfp (e.unit_mem i j)) _ hb
    have h : expect (e.unit i j Ω) (a*b) = expect Ω (star (e.unit i j) * (a*b*e.unit i j)) := by
      rw [expect_star_mul, mul_apply_eq_comp]
      rfl
    rw [h, e.unit_star, mul_assoc a, hc, ← mul_assoc a, ← mul_assoc,
      ← mul_assoc, e.row_corner ha, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [rowState, LinearMap.sum_apply, he, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul,
    e.sum_diag, one_mul]

def marginalProduct (Ω : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
  ∑ i, (e.spectrum.weights Ω i : ℂ) • e.rowState Ω i

theorem marginalProduct_mul (hd : e.spectrum.Diagonal Ω) (hfp : Apart F P)
    {a b : H →L[ℂ] H} (ha : a ∈ F) (hb : b ∈ P) :
    e.marginalProduct Ω (a*b) = expect Ω a * expect Ω b := by
  rw [hd a ha, Spectrum.mix_apply, Finset.sum_mul]
  simp only [marginalProduct, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    e.rowState_mul Ω hfp ha hb, mul_assoc]

theorem reference_sq (hd : e.spectrum.Diagonal Ω) (hfp : Apart F P)
    (u : Trial F P) :
    ‖u.reference Ω‖ ^ 2 =
      ∑ i, e.spectrum.weights Ω i * ∑ j, ‖(star u.operator) (e.unit i j Ω)‖ ^ 2 := by
  have he := u.product_value u hfp (φ := e.marginalProduct Ω)
    (fun _ ha _ hb => e.marginalProduct_mul hd hfp ha hb)
  have hp (v : H) : expect v (u.operator * star u.operator) =
      ((‖(star u.operator) v‖ ^ 2 : ℝ) : ℂ) := by
    simpa [inner_self_eq_norm_sq_to_K] using
      expect_star_mul v (star u.operator) (star u.operator)
  have hi := congrArg Complex.re he
  rw [show (inner ℂ (u.reference Ω) (u.reference Ω)).re =
      ‖u.reference Ω‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)] at hi
  simpa only [marginalProduct, rowState, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, hp, Complex.ofReal_re] using hi.symm

theorem projected_sq (v : H) : ∑ i, ‖e.unit i i v‖ ^ 2 = ‖v‖ ^ 2 := by
  have he : ∑ i, expect v (e.unit i i) = expect v 1 := by rw [← map_sum, e.sum_diag]
  have h (i : Fin n) : expect v (e.unit i i) = ((‖e.unit i i v‖ ^ 2 : ℝ) : ℂ) :=
    (e.ray i).expect_eq v
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← h, he]
  simp [expect_apply, inner_self_eq_norm_sq_to_K]

theorem projected_sq_le (i : Fin n) (v : H) : ‖e.unit i i v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  (Finset.single_le_sum (f := fun j => ‖e.unit j j v‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (e.projected_sq v)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
