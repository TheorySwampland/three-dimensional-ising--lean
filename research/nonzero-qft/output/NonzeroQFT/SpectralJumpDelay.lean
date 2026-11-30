module

public import NonzeroQFT.SpectralJump
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral jump with delay and reflection

An analytic remainder and a nonvanishing weight may be removed before applying
the support criterion. For nonnegative energies the reflected Cauchy transform
belongs to that remainder in the open upper half-plane.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set

namespace NonzeroQFT

/-- A common continuation still excludes spectral mass when the jump is
multiplied by a nonvanishing weight and a continuous remainder is added. -/
theorem measure_Ioo_eq_zero_of_weighted_spectralCauchy_extension {μ : Measure ℝ}
    [IsFiniteMeasure μ] {U : Set ℂ} {G W w : ℂ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hinterval : ∀ t ∈ Ioo a b, (t : ℂ) * I ∈ U)
    (hG : ContinuousOn G U) (hW : ContinuousOn W U) (hw : ContinuousOn w U)
    (hw_ne : ∀ q ∈ U, w q ≠ 0)
    (heq : EqOn G (fun q => W q + w q * spectralCauchyTransform μ q)
      (U ∩ {q | q.re ≠ 0})) :
    μ (Ioo a b) = 0 := by
  refine measure_Ioo_eq_zero_of_spectralCauchy_extension hU hinterval
    ((hG.sub hW).div hw hw_ne) ?_
  intro q hq
  change (G q - W q) / w q = spectralCauchyTransform μ q
  rw [heq hq, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hw_ne q hq.1)]

/-- For a measure supported on nonnegative energies, the reflected branch
`E - I * q` is analytic throughout the open upper half-plane. -/
theorem spectralCauchyTransform_neg_analyticOn_upperHalfPlane {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ.support ⊆ Ici 0) :
    AnalyticOn ℂ (fun q => spectralCauchyTransform μ (-q)) {q | 0 < q.im} := by
  have hC : AnalyticOn ℂ (spectralCauchyTransform μ) {q | q.im < 0} := by
    apply spectralCauchyTransform_analyticOn
    rintro q hq ⟨E, hE, heq⟩
    have him : E = q.im := by simpa [Complex.mul_re] using congrArg Complex.re heq
    exact (not_lt_of_ge (hμ hE)) (him ▸ hq)
  refine AnalyticOn.comp (f := spectralCauchyTransform μ) (g := fun q : ℂ => -q)
    hC analyticOn_id.neg ?_
  intro q hq
  change 0 < q.im at hq
  simpa using neg_neg_of_pos hq

/-- A common continuation of the two delayed branches forces a gap in the
positive-energy interval. The reflected tail, carrying `ν`, is analytic there. -/
theorem measure_Ioo_eq_zero_of_delayed_spectralCauchy_extension {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set ℂ} {G W : ℂ → ℂ} {a b A : ℝ}
    (ha : 0 ≤ a) (hν : ν.support ⊆ Ici 0)
    (hU : IsOpen U) (hinterval : ∀ t ∈ Ioo a b, (t : ℂ) * I ∈ U)
    (hG : AnalyticOn ℂ G U) (hW : AnalyticOn ℂ W U)
    (heq : EqOn G (fun q => W q + exp (-(I * q * (A : ℂ))) * spectralCauchyTransform μ q +
      exp (I * q * (A : ℂ)) * spectralCauchyTransform ν (-q)) (U ∩ {q | q.re ≠ 0})) :
    μ (Ioo a b) = 0 := by
  let V := U ∩ {q : ℂ | 0 < q.im}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_im)
  have hinterval' : ∀ t ∈ Ioo a b, (t : ℂ) * I ∈ V := by
    intro t ht
    exact ⟨hinterval t ht, by simpa [Complex.mul_im] using ha.trans_lt ht.1⟩
  have hA : AnalyticOn ℂ (fun q : ℂ => I * q * (A : ℂ)) V :=
    (analyticOn_const.mul analyticOn_id).mul analyticOn_const
  have hR : AnalyticOn ℂ (fun q => W q + exp (I * q * (A : ℂ)) *
      spectralCauchyTransform ν (-q)) V :=
    (hW.mono inter_subset_left).add
      (hA.cexp.mul ((spectralCauchyTransform_neg_analyticOn_upperHalfPlane hν).mono
        inter_subset_right))
  refine measure_Ioo_eq_zero_of_weighted_spectralCauchy_extension hV hinterval'
    (hG.mono inter_subset_left).continuousOn hR.continuousOn hA.neg.cexp.continuousOn
    (fun q _ => exp_ne_zero _) ?_
  intro q hq
  rw [heq ⟨hq.1.1, hq.2⟩]
  ac_rfl

end NonzeroQFT
