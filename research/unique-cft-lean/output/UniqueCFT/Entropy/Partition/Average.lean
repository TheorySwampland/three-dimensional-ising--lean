module

public import UniqueCFT.Entropy.Partition.Sample

/-! From a bound for samples on one common oriented lattice to a bound for
the averaged strip information. Translation invariance removes every
block-dependent shift after, and only after, the pointwise comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Sweep

namespace Partition.Layout

variable (p : Layout) {S : Finset Site → ℝ} {C : ℝ}

/-- Average a pointwise partition estimate. The comparison windows need
no mutual independence and may overlap. -/
theorem average_upper (he : S ∅ = 0) (hs : TranslationInvariant S)
    (h : ∀ᵐ ω ∂law,
      sampleInfo S (band (-p.G) 0 (p.n * p.L)) (band p.w (p.w + p.G) (p.n * p.L)) ω ≤
        ∑ i ∈ Finset.range p.n, sampleInfo S (p.patch (-p.G) i) (p.patch p.w i) ω +
        p.allowance C) :
    stripMI S p.G (p.n * p.L) p.w ≤
      p.n * stripMI S (p.G + 2 * p.d) (p.L + p.G + 2 * p.d) (p.w - 2 * p.d) +
      p.allowance C := by
  have h₁ := sampleInfo_average he (window_band (-p.G) 0 (p.n * p.L))
    (window_band p.w (p.w + p.G) (p.n * p.L))
  have hi (i : ℕ) (_ : i ∈ Finset.range p.n) :=
    (sampleInfo_average he (p.window_patch (-p.G) i) (p.window_patch p.w i)).1
  have hu := integrable_finsetSum (Finset.range p.n) hi
  have hc : Integrable (fun _ : Circle × ℂ => p.allowance C) law := integrable_const _
  have ht := integral_mono_ae h₁.1 (hu.add hc) h
  rw [h₁.2, integral_add' hu hc, integral_finsetSum _ hi] at ht
  simpa only [p.integral_patch he hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul, stripMI] using ht

end Partition.Layout

namespace Sweep

/-- Upper partition at arbitrary finite depth and spacing. The hypotheses
allow an arbitrary positive microscopic separation threshold. -/
def StripPartition (S : Finset Site → ℝ) (C d₀ : ℝ) : Prop :=
  ∀ (n : ℕ) (L G w d : ℝ), 0 < d → d₀ ≤ d → 8 * d ≤ w → w ≤ G → 8 * G ≤ L →
    stripMI S G (n * L) w ≤ n * stripMI S (G + 2 * d) (L + G + 2 * d) (w - 2 * d) +
      16 * C * n * (1 + G / d + L / G)

end Sweep
end UniqueCFT.Entropy
end
