module

public import StressTensor.Primary.Rotation.Limit
import UniqueCFT.Conformal.VariationExpectation
import StressTensor.Ward.Contact
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A smooth time-dependent magnetic test with common compact support
is differentiable in mean square. A fixed smooth cutoff dominates all
sufficiently small two-sided difference quotient errors. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

private theorem quotient_bound (u : ℝ → RealTest) (g : RealTest) (t : ℝ)
    (hs : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => u p.1 p.2))
    (hc : ∃ K : Set (Point 2), IsCompact K ∧ ∀ s, tsupport ⇑(u s) ⊆ K)
    (hd : ∀ x, HasDerivAt (fun s => u s x) (g x) t) :
    ∃ χ : RealTest, ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ∀ x, |(r⁻¹ • (u (t + r) - u t) - g) x| ≤ (δ • χ) x := by
  obtain ⟨K,hK,hk⟩ := hc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let b : ContDiffBump (0 : Point 2) :=
    ⟨|C| + 1, |C| + 1 + 1, add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos, lt_add_one _⟩
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  let P (r : ℝ) := u (t + r)
  have hP : ContDiff ℝ 1 (fun p : ℝ × Point 2 => P p.1 p.2) :=
    (hs.of_le (by simp)).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hd' (x : Point 2) : HasDerivAt (fun r => P r x) (g x) 0 :=
    HasDerivAt.comp_const_add (f := fun s => u s x) t 0 (by simpa using hd x)
  refine ⟨χ, fun δ hδ => ?_⟩
  have hu := Primary.Rotation.uniform (P := P) hP (show P 0 = u t by simp [P]) hd' hK hδ
  filter_upwards [self_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with r hr he x
  have hr' : r ≠ 0 := hr
  simp only [sub_apply, smul_apply, smul_eq_mul]
  by_cases hx : x ∈ K
  · have hχ : χ x = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC x hx).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    rw [hχ, mul_one, ← inv_mul_cancel_left₀ hr' (g x), ← mul_sub, sub_sub, abs_mul,
      abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hr'), mul_comm |r|]
    exact he x hx
  have hz (s : ℝ) : u s x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hk s h)
  have hg : g x = 0 := (hd x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hz))
  simp only [hz, hg, sub_zero, mul_zero, abs_zero]
  exact mul_nonneg hδ.le b.nonneg

/-- The time derivative of a compactly supported path is also its L²
derivative under the normalized magnetic field law. -/
theorem linearize (h : IsMagneticCFTLimit ν z μ R Δ)
    (u : ℝ → RealTest) (g : RealTest) (t : ℝ)
    (hs : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => u p.1 p.2))
    (hc : ∃ K : Set (Point 2), IsCompact K ∧ ∀ s, tsupport ⇑(u s) ⊆ K)
    (hd : ∀ x, HasDerivAt (fun s => u s x) (g x) t) :
    Tendsto (fun r : ℝ => ∫ ψ : TemperedField, (ψ (r⁻¹ • (u (t+r) - u t) - g)) ^ 2 ∂μ.toMeasure)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨χ,hχ⟩ := quotient_bound u g t hs hc hd
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro ε hε
  let M := ∫ ψ : TemperedField, (ψ χ) ^ 2 ∂μ.toMeasure
  have ht : Tendsto (fun δ : ℝ => δ ^ 2 * M) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using (h₀.pow 2).mul_const M
  obtain ⟨δ,hδ,hsmall⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hε)).exists
  filter_upwards [hχ δ hδ] with r hr
  refine ((Primary.Rotation.pairs h.1).second_moment_le (Ward.integrable_products h.1)
    (χ := δ • χ) hr).trans_lt ?_
  simp only [map_smul, smul_eq_mul, mul_pow, integral_const_mul]
  exact hsmall

end StressTensor.IsingIII.Deformation.Variation
