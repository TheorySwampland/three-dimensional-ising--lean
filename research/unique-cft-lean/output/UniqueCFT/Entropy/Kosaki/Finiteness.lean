module

public import UniqueCFT.Entropy.Kosaki.Sandwich

/-! Finiteness on the outer algebra by applying the inner comparison to
a larger pair of regions with uniformly bounded mutual information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set MeasureTheory
open scoped ENNReal

variable {F : ℕ → ℝ → ℝ} {L : ℝ → ℝ} {C : ℝ}

/-- Fatou's lemma yields actual integrability of a limiting test function
from pointwise lower comparison with a family of bounded entropies. -/
theorem TestSequence.integrableOn_limit (h : TestSequence F)
    (hm : AEStronglyMeasurable (integrand L) (volume.restrict (Ioi 0)))
    (hp : ∀ t : ℝ, 0 < t → 1 / (1 + t) ≤ L t)
    (hinner : ∀ t : ℝ, 0 < t → L t ≤ liminf (fun n => F n t) atTop)
    (hbound : ∀ᶠ n in atTop, entropyIntegral (F n) ≤ C) :
    IntegrableOn (integrand L) (Ioi 0) := by
  let u (n : ℕ) (t : ℝ) := ENNReal.ofReal (integrand (F n) t)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] integrand L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (hp t ht)
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  have hpoint (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (integrand L t) ≤ liminf (fun n => u n t) atTop := by
    let v (n : ℕ) := integrand (F n) t
    have hl : IsBoundedUnder (· ≥ ·) atTop v :=
      isBoundedUnder_of_eventually_ge (.of_forall fun n => h.positive n t ht)
    have hu : IsBoundedUnder (· ≤ ·) atTop v :=
      isBoundedUnder_of_eventually_le (.of_forall fun n => sub_le_sub
        (h.upper n t ht) (le_refl (1 / (1 + t))))
    refine (ENNReal.ofReal_le_ofReal (h.inner_integrand hinner t ht)).trans_eq ?_
    exact ENNReal.ofReal_mono.map_limsInf_of_continuousAt (F := map v atTop)
      ENNReal.continuous_ofReal.continuousAt hu.isCoboundedUnder_ge hl
  have hm' (n : ℕ) : AEMeasurable (u n) (volume.restrict (Ioi 0)) :=
    (h.integrable n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => u n t) atTop := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpoint t ht
    _ ≤ liminf (fun n => ∫⁻ t in Ioi (0 : ℝ), u n t) atTop := lintegral_liminf_le' hm'
    _ ≤ ENNReal.ofReal C := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [hbound] with n hn
      have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] integrand (F n) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact h.positive n t ht
      rw [show (∫⁻ t in Ioi (0 : ℝ), u n t) = ENNReal.ofReal (entropyIntegral (F n)) from
        (ofReal_integral_eq_lintegral_ofReal (h.integrable n) hpos).symm]
      exact ENNReal.ofReal_le_ofReal hn
    _ < ∞ := ENNReal.ofReal_lt_top

end UniqueCFT.Entropy.Kosaki
end
