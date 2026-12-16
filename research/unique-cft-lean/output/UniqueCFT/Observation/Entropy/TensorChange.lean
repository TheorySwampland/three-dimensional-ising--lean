module

public import UniqueCFT.Observation.Entropy.Tensor

/-! Conditional tensor criterion for a single patch. The right side has
the form needed by the patch summation, with the velocity separated
from all moment constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v g : ∀ i, Ω i → ℝ}
variable {a : ι → ℕ → ℝ} {K K' t A r H p δ : ℝ}

/-- A dimension-independent patch constant. The amplitude used for the
coarse series tail and the size of that tail do not enter this number. -/
def patchConstant (δ K A r : ℝ) : ℝ :=
  logMomentFactor δ (1 + K) * Real.sqrt (A / (1 - r)) ^ (1 - δ)

theorem patchConstant_nonneg (hδ' : δ < 1) (K A r : ℝ) : 0 ≤ patchConstant δ K A r :=
  mul_nonneg (logMomentFactor_nonneg hδ' _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- A per-order sharp estimate and an independent tail from amplified
signals yield the linear estimate on the local density difference. -/
theorem LimL2Bound.of_amplified_tensors
    (hK : 0 ≤ K') (ht : 1 < t) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (he : ∀ᶠ i in l, TensorEstimate (Γ i) (u i) (v i) (a i) (2 * K') (t ^ 2)⁻¹)
    (ho : ∀ n, ∀ c > A * H ^ 2 * r ^ n * n.factorial, ∀ᶠ i in l, a i n ≤ c) :
    LimL2Bound l Γ (fun i x => v i x - u i x) (Real.sqrt (A / (1 - r)) * H) := by
  have hθ : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ht (by decide))
  refine of_tensor_estimates (by positivity) (inv_nonneg.mpr (sq_nonneg t)) hθ
    (mul_nonneg hA (sq_nonneg H)) hr hr' (mul_nonneg (Real.sqrt_nonneg _) hH) ?_ he ho
  rw [mul_pow, Real.sq_sqrt (div_nonneg hA (sub_nonneg.mpr hr'.le)), div_mul_eq_mul_div]

/-- A complete single-patch criterion combining the conditional mixture
series, interpolation and exterior-factor cancellation. The measure Γ'
is the actual full input law for this patch. -/
theorem LimL2Bound.log_change_of_tensors [∀ i, IsProbabilityMeasure (Γ i)]
    (hK : 0 ≤ K') (ht : 1 < t) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p)
    (he : ∀ᶠ i in l, TensorEstimate (Γ i) (u i) (v i) (a i) (2 * K') (t ^ 2)⁻¹)
    (ho : ∀ n, ∀ c > A * H ^ 2 * r ^ n * n.factorial, ∀ᶠ i in l, a i n ≤ c)
    (hm : ∀ᶠ i in l, LocalMoments (Γ i) (u i) (v i) (g i) p K)
    {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Γ' : ∀ i, Measure (Ω' i)}
    {T : ∀ i, Ω' i → Ω i} {q u' v' : ∀ i, Ω' i → ℝ}
    (hT : ∀ᶠ i in l, MeasurePreserving (T i) (Γ' i) (densityMeasure (Γ i) (g i)))
    (hq : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, 0 < q i x)
    (hU : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, u' i x = q i x * u i (T i x))
    (hV : ∀ᶠ i in l, ∀ᵐ x ∂Γ' i, v' i x = q i x * v i (T i x)) :
    LimL2Bound l Γ' (fun i x => Real.log (v' i x) - Real.log (u' i x))
      (patchConstant δ K A r * H ^ (1 - δ)) := by
  have hd := of_amplified_tensors hK ht hA hr hr' hH he ho
  have h₀ := mul_nonneg (Real.sqrt_nonneg (A / (1 - r))) hH
  simpa only [Real.mul_rpow (Real.sqrt_nonneg _) hH, patchConstant, mul_assoc] using
    hd.log_density_change_joint hδ hδ' hp h₀ hm hT hq hU hV

end UniqueCFT.Observation
end
