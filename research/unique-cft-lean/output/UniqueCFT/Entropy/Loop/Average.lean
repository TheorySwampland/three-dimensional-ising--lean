module

public import UniqueCFT.Entropy.Loop.Upper

/-! One-sided radius averages. The error from the true upper wing is
tested in absolute value. Neither the second contact nor the interior
pressure needs a transfer estimate for this upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.SingleWing

open Real MeasureTheory Set

variable {Ω X : Type*} [MeasurableSpace Ω]

/-- Finite-mesh integrability of the six readings on the same test. -/
structure Average (μ : Measure Ω) (q : Ω → SingleWing X) : Prop where
  potential : Integrable (fun u => (q u).potential) μ
  separated : Integrable (fun u => (q u).separated) μ
  gap : Integrable (fun u => (q u).gap) μ
  straight : Integrable (fun u => (q u).straight) μ
  anchor : Integrable (fun u => (q u).anchor) μ
  work : Integrable (fun u => (q u).work) μ

namespace Average

variable {μ : Measure Ω} {q : Ω → SingleWing X}

theorem upper (h : Average μ q) :
    (∫ u, (q u).potential ∂μ) ≤
      (∫ u, (q u).separated ∂μ) / 2 + (∫ u, (q u).gap ∂μ) / 2 +
      3 * π * (∫ u, (q u).straight ∂μ) + π * (∫ u, (q u).anchor ∂μ) +
      12 * π * ∫ u, (q u).work ∂μ := by
  have ht := (h.separated.div_const 2).add (h.gap.div_const 2)
  have hu := ht.add (h.straight.const_mul (3 * π))
  have hv := hu.add (h.anchor.const_mul π)
  have hw := hv.add (h.work.const_mul (12 * π))
  have he := integral_mono h.potential hw (fun u => (q u).upper)
  simp only [Pi.add_def] at ht hu hv he
  rw [integral_add hv (h.work.const_mul _), integral_add hu (h.anchor.const_mul _),
    integral_add ht (h.straight.const_mul _), integral_add (h.separated.div_const _)
      (h.gap.div_const _), integral_div, integral_div, integral_const_mul, integral_const_mul,
    integral_const_mul] at he
  exact he

/-- The bound before smoothing in time. The anchor and the straight
reading are allowed separate costs. In particular their radius laws
do not have to coincide. -/
theorem bound [IsProbabilityMeasure μ] (h : Average μ q) {J G L Y : ℝ}
    (hj : ∀ᵐ u ∂μ, (q u).separated ≤ J)
    (hg : ∀ᵐ u ∂μ, (q u).gap ≤ G)
    (hl : (∫ u, (q u).anchor ∂μ) ≤ L)
    (hy : (∫ u, (q u).straight ∂μ) ≤ Y) :
    (∫ u, (q u).potential ∂μ) ≤ (J + G) / 2 + 3 * π * Y + π * L +
      12 * π * ∫ u, (q u).work ∂μ := by
  have h₁ := integral_mono_ae h.separated (integrable_const J) hj
  have h₂ := integral_mono_ae h.gap (integrable_const G) hg
  rw [integral_const, probReal_univ, one_smul] at h₁ h₂
  linarith only [h.upper, h₁, h₂, mul_le_mul_of_nonneg_left hl pi_pos.le,
    mul_le_mul_of_nonneg_left hy pi_pos.le]

/-- Form suitable for time convolution with a bounded log-radius window. -/
theorem local_bound [IsProbabilityMeasure μ] (h : Average μ q) {J G D E Y : ℝ}
    (hj : ∀ᵐ u ∂μ, (q u).separated ≤ J)
    (hg : ∀ᵐ u ∂μ, (q u).gap ≤ G)
    (hl : (∫ u, (q u).anchor ∂μ) ≤ D * (1 + Y))
    (hy : (∫ u, (q u).straight ∂μ) ≤ E * Y) :
    (∫ u, (q u).potential ∂μ) ≤ (J + G) / 2 + π * D + π * (3 * E + D) * Y +
      12 * π * ∫ u, (q u).work ∂μ := by
  exact (h.bound hj hg hl hy).trans_eq (by ring)

end Average
end UniqueCFT.Geometry.SingleWing
end
