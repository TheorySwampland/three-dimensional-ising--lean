module

public import UniqueCFT.Entropy.FiniteChain.RowSum
public import UniqueCFT.Entropy.FiniteChain.Score

/-! The uniform reference row sum is the entropy resolvent for
matrix averaging on the full algebra. This identification requires
no relation between the two algebras before integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open Set MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} {t : ℝ} (e : Chart F n)

theorem average_expect_penalty (Ω : H) (X : H →L[ℂ] H) :
    (e.average (expect Ω) (X * star X)).re =
      (n : ℝ)⁻¹ * ∑ i, ∑ j, ‖star X (e.unit i j Ω)‖ ^ 2 := by
  have hs (i j : Fin n) :
      (expect Ω (e.unit i j * (X * star X) * e.unit j i)).re =
      ‖star X (e.unit j i Ω)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (star X (e.unit j i Ω)), ← mul_apply_eq_comp,
      ← expect_star_mul, star_mul, e.unit_star, star_star]
    simp only [mul_assoc]
    rfl
  rw [e.average_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  simp only [Complex.re_sum, hs]
  rw [Finset.sum_comm]

theorem score_eq (Ω : H) (P : VonNeumannAlgebra H) (_hn : n ≠ 0) (ht : 0 < t) :
    FiniteChain.score (join F P) (expect Ω) (e.average (expect Ω)) t =
      ∑ i, e.uniformRow Ω P i t := by
  rw [← e.uniform_total_eq Ω P ht, FiniteChain.score]
  apply iSup_congr
  intro X
  rw [e.uniform_total, e.average_expect_penalty, expect_star_mul,
    expect_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ) (X.val Ω)]
  rfl

theorem relative_average (hΩ : ‖Ω‖ = 1) (hn : n ≠ 0)
    (hd : e.spectrum.Diagonal Ω) (hfp : Apart F P) :
    IntegrableOn (integrand (FiniteChain.score (join F P) (expect Ω)
      (e.average (expect Ω)))) (Ioi 0) ∧
      FiniteChain.relative (join F P) (expect Ω) (e.average (expect Ω)) =
        mutualInfo Ω F P - factorEntropy Ω F + Real.log n := by
  have he : EqOn (integrand (FiniteChain.score (join F P) (expect Ω)
      (e.average (expect Ω)))) (fun t => ∑ i, e.uniformGap Ω P i t) (Ioi 0) := by
    intro t ht
    rw [integrand, e.score_eq Ω P hn ht]
    simp only [uniformGap, Finset.sum_sub_distrib, ← Finset.sum_div, e.spectrum.sum_weights hΩ]
  have hi := e.uniform_information hΩ hn hd hfp
  exact ⟨hi.1.congr_fun he.symm measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi
    he).trans hi.2⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
