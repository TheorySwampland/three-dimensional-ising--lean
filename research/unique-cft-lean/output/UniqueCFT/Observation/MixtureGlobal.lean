module

public import UniqueCFT.Observation.Entropy.Tensor

/-! A fixed observation domain with no conditioning. Convergence at each
tensor order and a single amplified second moment imply convergence of
the full densities in mean square, even when the observation space varies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section Fixed

variable {Ω Ω' κ : Type*} [Fintype Ω] [Fintype Ω'] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem tensorEstimate (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis κ ℝ E)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    {K t : ℝ} (ht : 1 < t)
    (hU : RpowBound (stdGaussian E) (density p (fun i => t • S i)) 2 K)
    (hV : RpowBound (stdGaussian E) (density q (fun j => t • T j)) 2 K) :
    TensorEstimate (stdGaussian E) (density p S) (density q T)
      (momentDistanceSq p q S T b) (2 * K) (t ^ 2)⁻¹ := by
  refine ⟨isDensity p S hp hp1, isDensity q T hq hq1,
    integrable_density_sub_sq q p T S, ?_, ?_⟩
  · simpa only [sub_sq_comm (density p S _) (density q T _)] using
      hasSum_momentDistanceSq p q S T b
  · have hs := hasSum_momentDistanceSq p q (fun i => t • S i) (fun j => t • T j) b
    simp only [momentDistanceSq_smul] at hs
    exact factorial_term_le_of_scaled (zero_lt_one.trans ht)
      (momentDistanceSq_nonneg p q S T b) hs
      (integral_sub_sq_le_of_rpowBound (isDensity p _ hp hp1) (isDensity q _ hq hq1)
        hU hV (integrable_density_sub_sq p q _ _))

end Fixed

section Limit

variable {ι : Type*} {l : Filter ι} {E Ω Ω' κ : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, Fintype (κ i)]

theorem limL2Bound_zero (p : ∀ i, Ω i → ℝ) (q : ∀ i, Ω' i → ℝ)
    (S : ∀ i, Ω i → E i) (T : ∀ i, Ω' i → E i)
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (E i))
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∀ i, ∑ j, p i j = 1)
    (hq : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i, ∑ j, q i j = 1)
    {K t : ℝ} (ht : 1 < t) (hK : 0 ≤ K)
    (hamp : ∀ᶠ i in l, RpowBound (stdGaussian (E i)) (density (p i) (fun j => t • S i j)) 2 K ∧
      RpowBound (stdGaussian (E i)) (density (q i) (fun j => t • T i j)) 2 K)
    (ho : ∀ n, Tendsto (fun i => momentDistanceSq (p i) (q i) (S i) (T i) (b i) n) l (𝓝 0)) :
    LimL2Bound l (fun i => stdGaussian (E i))
      (fun i y => density (q i) (T i) y - density (p i) (S i) y) 0 := by
  have hθ : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide))
  refine LimL2Bound.of_tensor_estimates (mul_nonneg zero_le_two hK)
    (inv_nonneg.mpr (sq_nonneg t)) hθ (A := 0) le_rfl (r := 0) le_rfl zero_lt_one
    le_rfl (by simp) (hamp.mono fun i hi =>
      tensorEstimate (p i) (q i) (S i) (T i) (b i) (hp i) (hp1 i) (hq i) (hq1 i)
        ht hi.1 hi.2) ?_
  intro n c hc
  simp only [zero_mul] at hc
  exact (ho n).eventually (ge_mem_nhds hc)

end Limit

end UniqueCFT.Observation.Mixture
end
