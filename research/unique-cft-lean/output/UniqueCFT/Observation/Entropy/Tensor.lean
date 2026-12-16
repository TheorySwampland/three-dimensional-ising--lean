module

public import UniqueCFT.Observation.Entropy.Change
public import UniqueCFT.Observation.Entropy.Tail

/-! From conditional tensor estimates to microscopic density bounds.
The dimension, the exterior record and both finite spin spaces may vary
with the microscopic index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Filter

/-- The finite-dimensional identities and the coarse geometric envelope.
The coefficient is the *unscaled* squared distance between order-n tensors. -/
structure TensorEstimate {Y : Type*} [MeasurableSpace Y] (Γ : Measure Y)
    (u v : Y → ℝ) (a : ℕ → ℝ) (K θ : ℝ) : Prop where
  first : IsDensity Γ u
  last : IsDensity Γ v
  integrable : Integrable (fun x => (v x - u x) ^ 2) Γ
  series : HasSum (fun n => a n / n.factorial) (∫ x, (v x - u x) ^ 2 ∂Γ)
  bound : ∀ n, a n ≤ K * θ ^ n * n.factorial

namespace Mixture

variable {X : Type*} [MeasurableSpace X] {Ω Ω' ι : Type*}
  [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The finite mixture supplies the required estimate from two second
moments at a single amplitude strictly greater than one. -/
theorem conditionalTensorEstimate (ρ : Measure X) [IsProbabilityMeasure ρ]
    (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (S : Ω → E) (T : Ω' → E)
    (b : OrthonormalBasis ι ℝ E)
    (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
    (hp1 : ∀ x, ∑ i, p x i = 1)
    (mq : ∀ j, Measurable fun x => q x j) (hq : ∀ x j, 0 ≤ q x j)
    (hq1 : ∀ x, ∑ j, q x j = 1)
    {K t : ℝ} (ht : 1 < t)
    (hU : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p (fun i => t • S i)) 2 K)
    (hV : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity q (fun j => t • T j)) 2 K) :
    TensorEstimate (ρ.prod (stdGaussian E)) (conditionalDensity p S) (conditionalDensity q T)
      (conditionalMomentDistanceSq ρ p q S T b) (2 * K) (t ^ 2)⁻¹ := by
  refine ⟨isDensity_conditionalDensity ρ p S mp hp hp1, isDensity_conditionalDensity ρ q T mq hq hq1,
    integrable_conditionalDensity_sub_sq ρ q p T S mq hq hq1 mp hp hp1, ?_,
    conditionalMomentDistanceSq_le_of_scaled ρ p q S T b mp hp hp1 mq hq hq1 ht hU hV⟩
  simpa only [sub_sq_comm (conditionalDensity p S _) (conditionalDensity q T _)] using
    hasSum_conditionalMomentDistanceSq ρ p q S T b mp hp hp1 mq hq hq1

end Mixture

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v : ∀ i, Ω i → ℝ}
variable {a : ι → ℕ → ℝ} {K θ A r D H : ℝ}

namespace LimL2Bound

/-- Density L² control with a separate asymptotic estimate at each order.
The microscopic cutoff for the sharp bound may depend on n. -/
theorem of_tensor_estimates (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hD : 0 ≤ D) (hs : A / (1 - r) ≤ D ^ 2)
    (he : ∀ᶠ i in l, TensorEstimate (Γ i) (u i) (v i) (a i) K θ)
    (hp : ∀ n, ∀ c > A * r ^ n * n.factorial, ∀ᶠ i in l, a i n ≤ c) :
    LimL2Bound l Γ (fun i x => v i x - u i x) D := by
  apply of_density_integral hD (he.mono fun _ hi => ⟨hi.first, hi.last⟩)
    (he.mono fun _ hi => hi.integrable)
  intro d hd
  have hd' := hs.trans_lt (pow_lt_pow_left₀ hd hD (by decide : (2 : ℕ) ≠ 0))
  exact (eventually_factorial_series_lt (he.mono fun _ hi => hi.series)
    hK hθ hθ' hA hr hr' (he.mono fun _ hi => hi.bound) hp hd').mono fun _ hh => hh.le

/-- The linear factor in the velocity H survives the moment series.
The coarse envelope can be independent of H, including when H is zero. -/
theorem of_tensor_limsup (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (he : ∀ᶠ i in l, TensorEstimate (Γ i) (u i) (v i) (a i) K θ)
    (hp : ∀ n, limsup (fun i => a i n) l ≤ A * H ^ 2 * r ^ n * n.factorial) :
    LimL2Bound l Γ (fun i x => v i x - u i x) (Real.sqrt (A / (1 - r)) * H) := by
  have h₀ := div_nonneg hA (sub_nonneg.mpr hr'.le)
  apply of_tensor_estimates hK hθ hθ' (mul_nonneg hA (sq_nonneg H)) hr hr'
    (mul_nonneg (Real.sqrt_nonneg _) hH) _ he
  · intro n c hc
    have hb : IsBoundedUnder (· ≤ ·) l (fun i => a i n) :=
      ⟨_, he.mono fun i hi => hi.bound n⟩
    exact (eventually_lt_of_limsup_lt ((hp n).trans_lt hc) hb).mono fun _ hi => hi.le
  · rw [mul_pow, Real.sq_sqrt h₀, div_mul_eq_mul_div]

end LimL2Bound
end UniqueCFT.Observation
end
