module

public import UniqueCFT.Entropy.Loop.Corner.PivotGraph
public import Mathlib.MeasureTheory.Integral.Prod

/-! A nonnegative pressure difference with zero integral in every
bounded strip vanishes on almost every line, almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open MeasureTheory Real Set Filter TwoSided

variable {S : Finset Site → ℝ} {s M : ℝ}

private theorem ae_of_zero_strip {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℝ → ℝ → ℝ} (hi : Integrable (Function.uncurry f) (μ.prod ν))
    (hp : 0 ≤ Function.uncurry f) (hz : (∫ x, ∫ β, f x β ∂ν ∂μ) = 0) :
    ∀ᵐ β ∂ν, ∀ᵐ x ∂μ, f x β = 0 := by
  have h0 : (∫ p, Function.uncurry f p ∂μ.prod ν) = 0 := (integral_prod _ hi).trans hz
  have hh : ∀ᵐ p ∂μ.prod ν, f p.1 p.2 = 0 :=
    (integral_eq_zero_iff_of_nonneg hp hi).mp h0
  have hswap : ∀ᵐ p ∂ν.prod μ, f p.2 p.1 = 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh
  exact Measure.ae_ae_of_ae_prod hswap

theorem ae_gap_of_integral (h : StripEntropy S M) (he : ExteriorDecay S)
    (hz : ∀ A : ℝ, (∫ x in Ioo (-A) A, ∫ β in Ioo 0 (π/2), gap S s x β) = 0) :
    ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ x : ℝ,
      inside S (graph s β) (Complex.mk (-profile s β x) (-x)) =
        pressure S (graph s β) (Complex.mk (-profile s β x) (-x)) := by
  have ha (n : ℕ) : ∀ᵐ β ∂volume.restrict (Ioo 0 (π/2)), ∀ᵐ x : ℝ,
      x ∈ Ioo (-(n:ℝ)) n → gap S s x β = 0 := by
    let μ := volume.restrict (Ioo (-(n:ℝ)) n)
    let ν := volume.restrict (Ioo 0 (π/2))
    have hi : Integrable (Function.uncurry (gap S s)) (μ.prod ν) := by
      exact Integrable.of_bound (measurable_gap S s).aestronglyMeasurable (2*M)
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]
          exact gap_bound h.site s p.1 p.2)
    have hp : 0 ≤ Function.uncurry (gap S s) := fun p => gap_nonneg h he s p.1 p.2
    exact (ae_of_zero_strip hi hp (hz n)).mono fun _ hb =>
      (ae_restrict_iff' measurableSet_Ioo).mp hb
  filter_upwards [ae_all_iff.mpr ha] with β hb
  have hu : ∀ᵐ x : ℝ, gap S s x β = 0 := by
    filter_upwards [ae_all_iff.mpr hb] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact hx n (abs_lt.mp hn)
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hu]
    with x hx
  change gap S s (-x) β = 0 at hx
  rw [gap,mark,neg_neg] at hx
  exact sub_eq_zero.mp hx

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
