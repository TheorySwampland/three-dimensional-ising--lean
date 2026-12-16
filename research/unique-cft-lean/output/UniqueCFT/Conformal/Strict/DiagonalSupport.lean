module

public import UniqueCFT.Conformal.FiniteChain.Block

/-! A finite sample support depends only on its positive form, even
when the sample vectors are linearly dependent. This allows the middle
row to be replaced by its canonical matrix average when computing its
algebraic support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Sample

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s t : Sample H}

theorem form_norm (s : Sample H) [CompleteSpace H] (A : H →L[ℂ] H) :
    (s.form (star A * A)).re = ∑ i, ‖A (s.vector i)‖ ^ 2 := by
  simp only [form,LinearMap.sum_apply,expect_star_mul,Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem support_le_of_form [CompleteSpace H] (h : s.form = t.form) : s.support ≤ t.support := by
  have : FiniteDimensional ℂ t.support := FiniteDimensional.span_of_finite ℂ
    (Set.finite_range t.vector)
  let P := t.support.starProjection
  let A := 1 - P
  have ht (i : t.Index) : A (t.vector i) = 0 := by
    change t.vector i - P (t.vector i) = 0
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr (t.vector_mem i)).symm
  have hs : ∑ i, ‖A (s.vector i)‖ ^ 2 = 0 := by
    rw [← form_norm,h,form_norm]
    simp [ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg ‖A (s.vector i)‖)).mp hs i (Finset.mem_univ _)
  have he : s.vector i - P (s.vector i) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm

theorem support_eq_of_form [CompleteSpace H] (h : s.form = t.form) : s.support = t.support :=
  le_antisymm (support_le_of_form h) (support_le_of_form h.symm)

theorem support_of_average [CompleteSpace H] {F : VonNeumannAlgebra H} {n : ℕ}
    (e : Chart F n) (hn : n ≠ 0) {Ω : H} (h : s.form = e.average (expect Ω)) :
    s.support = ((pure Ω).expand e hn).support :=
  support_eq_of_form (h.trans (by rw [expand_form,pure_form]))

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Sample
end
