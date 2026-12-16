module

public import UniqueCFT.Entropy.WordRowResolvent
public import UniqueCFT.Entropy.WordPurification
public import UniqueCFT.Entropy.Purification.Information

/-! Integrating the independent rows and summing complementary contributions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

open MeasureTheory Set Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart F n)

theorem mutual_eq_row_sum (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω) (hfp : Apart F P) :
    mutualInfo Ω F P = ∑ i, ∫ t in Ioi (0 : ℝ), e.rowGap Ω P i t := by
  have he : EqOn (integrand (resolvent Ω F P))
      (fun t => ∑ i, e.rowGap Ω P i t) (Ioi 0) := by
    intro t ht
    rw [integrand, e.resolvent_eq_sum hΩ hd hfp ht]
    simp only [rowGap, Finset.sum_sub_distrib, ← Finset.sum_div, e.spectrum.sum_weights hΩ]
  unfold mutualInfo entropyIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_finsetSum _ (fun i _ => e.rowGap_integrable hΩ P i)]

theorem purification_of_rows (hΩ : ‖Ω‖ = 1) (hd : e.spectrum.Diagonal Ω) (hpf : Apart P F)
    (hr : ∀ i : Fin n, (∫ t in Ioi (0 : ℝ), e.rowGap Ω P i t) +
      (∫ t in Ioi (0 : ℝ), e.rowGap Ω (cap P F) i t) =
        -2 * (e.spectrum.weights Ω i * Real.log (e.spectrum.weights Ω i))) :
    mutualInfo Ω F P + mutualInfo Ω F (cap P F) = 2 * factorEntropy Ω F := by
  rw [e.mutual_eq_row_sum hΩ hd hpf.symm, e.mutual_eq_row_sum hΩ hd (cap_apart P F).symm,
    hd.factor_eq, Spectrum.entropy, mul_neg, ← neg_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => hr i)

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
