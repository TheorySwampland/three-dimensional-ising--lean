module

public import UniqueCFT.Lattice.FiniteArm.Transport
public import UniqueCFT.Selection.PotentialPartial
public import UniqueCFT.Selection.PotentialUpper
import Mathlib.Tactic.Linarith

/-! Keep the two nonnegative radius remainders before taking the
reference average. The ordinary fixed-aperture derivative and the
partial-derivative input for quiet windows then come from the same
physical estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Filter Set Real
open QFTModel.Ising3D

/-- The actual retained-minus-strip slope at one shifted log-radius. -/
def retainedGap (ν : CriticalState) (P : AngularProfile) (C ε t : ℝ) :=
  retainedReading ν P.α P.p C ε t - pairReading ν P.α t

/-- One coordinate error before the reference-square average. -/
def partialError (ν : CriticalState) (P : AngularProfile) (K r ε t : ℝ) :=
  K * ε ^ r * (1 + armReading ν P.α 1 t)

/-- Two radius derivatives and the positive parts saved on the two
sides of a contact at the given aperture and time. -/
structure RadiusPressure (ν : CriticalState) (P : AngularProfile) (C K r ε t : ℝ) where
  first : ℝ × ℝ → ℝ
  second : ℝ × ℝ → ℝ
  left : ℝ × ℝ → ℝ
  right : ℝ × ℝ → ℝ
  regular : RadiusDerivatives (radiusAverage P.α (angularAt P.ρ P.U ε) t)
    first second P.a P.b
  finite : Integrable (fun z => left z + right z) (labelSquare P.a P.b)
  nonneg : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ left z ∧ 0 ≤ right z
  lower : ∀ᵐ z ∂labelSquare P.a P.b,
    π/2 * retainedGap ν P C ε (t + z.1) + left z - partialError ν P K r ε t ≤ first z ∧
    π/2 * retainedGap ν P C ε (t + z.2) + right z - partialError ν P K r ε t ≤ second z

namespace RadiusPressure

variable {ν : CriticalState} {P : AngularProfile} {C K r ε t : ℝ}

/-- Reference average of the two saved contributions. -/
def remainder (h : RadiusPressure ν P C K r ε t) :=
  ∫ z, h.left z + h.right z ∂labelSquare P.a P.b

theorem remainder_nonneg (h : RadiusPressure ν P C K r ε t) : 0 ≤ h.remainder :=
  integral_nonneg_of_ae (h.nonneg.mono fun _ hz => add_nonneg hz.1 hz.2)

/-- Dropping the positive parts gives the input used on quiet windows. -/
theorem partials (hK : 0 ≤ K) (hr : 0 < r)
    (h : ∀ ε ∈ Ioc 0 P.η, ∀ t, Nonempty (RadiusPressure ν P C K r ε t)) :
    PartialTransport P (retainedReading ν P.α P.p C) (pairReading ν P.α) (armReading ν P.α 1) K r := by
  refine ⟨hK, hr, Eventually.of_forall fun i => Eventually.of_forall fun t => ?_⟩
  obtain ⟨w⟩ := h _ (P.admissible i) t
  refine ⟨w.first, w.second, w.regular, ?_⟩
  filter_upwards [w.nonneg, w.lower] with z hz hl
  unfold retainedGap partialError at hl
  exact ⟨by linarith only [hz.1, hl.1], by linarith only [hz.2, hl.2]⟩

/-- A one-sided bound for both coordinate derivatives follows from the
actual strip estimate at every real center. -/
theorem square (h : RadiusPressure ν P C K r ε t)
    (hs : Reserve P.p C P.η) (hε : ε ∈ Ioc 0 P.η) :
    ∃ e : ℝ, SquareSlope (radiusAverage P.α (angularAt P.ρ P.U ε) t)
      h.first h.second P.a P.b e := by
  obtain ⟨D, hD⟩ := plane_smoothed_pair_bound ν P.kernel
  have hg (u : ℝ) : -D ≤ retainedGap ν P C ε u := by
    have h₁ : 0 ≤ retainedReading ν P.α P.p C ε u :=
      (hs.retained hε).reading_nonneg ν P.kernel u
    have h₂ : pairReading ν P.α u ≤ D := (hD u).2
    unfold retainedGap
    linarith only [h₁, h₂]
  let e := π / 2 * D + partialError ν P K r ε t
  have hd := (P.bounds.growth P.density P.measurable hε).data P.kernel
  refine ⟨|e|, h.regular.square P.bounds.width (abs_nonneg _)
    (hd.label_integrable P.kernel t) ?_⟩
  filter_upwards [h.nonneg, h.lower] with z hz hl
  have he : e ≤ |e| := le_abs_self _
  have ha := mul_le_mul_of_nonneg_left (hg (t + z.1)) (half_pos pi_pos).le
  have hb := mul_le_mul_of_nonneg_left (hg (t + z.2)) (half_pos pi_pos).le
  unfold e at *
  exact ⟨by linarith only [hz.1, hl.1, he, ha], by linarith only [hz.2, hl.2, he, hb]⟩

/-- Keep both positive parts when estimating the common time derivative. -/
theorem stationary (h : RadiusPressure ν P C K r ε t)
    (hs : Reserve P.p C P.η) (hε : ε ∈ Ioc 0 P.η) :
    π/2 * (∫ z, paired (retainedReading ν P.α P.p C) (pairReading ν P.α) ε t z
      ∂labelSquare P.a P.b) + h.remainder - 2 * partialError ν P K r ε t ≤
        deriv (P.read ε) t := by
  have := labelSquare.probability P.bounds.width
  have hi : Integrable (paired (retainedReading ν P.α P.p C) (pairReading ν P.α) ε t)
      (labelSquare P.a P.b) :=
    (hs.retained hε).paired_integrable ν P.kernel P.bounds.width t rfl
  have hpair := hi.const_mul (π / 2)
  have he := integral_mono_ae
    ((hpair.add h.finite).sub (integrable_const (2 * partialError ν P K r ε t)))
    (h.regular.first.add h.regular.second) (by
      filter_upwards [h.lower] with z hz
      simp only [Pi.add_apply, Pi.sub_apply, paired]
      unfold retainedGap at hz
      linarith only [hz.1, hz.2])
  have hf : Integrable (fun z => π / 2 *
      paired (retainedReading ν P.α P.p C) (pairReading ν P.α) ε t z + (h.left z + h.right z))
      (labelSquare P.a P.b) := hpair.add h.finite
  simp only [Pi.add_apply, Pi.sub_apply] at he
  rw [integral_sub hf (integrable_const _), integral_add hpair h.finite, integral_const_mul,
    integral_const, probReal_univ, one_smul] at he
  obtain ⟨e, hg⟩ := h.square hs hε
  exact he.trans (((P.bounds.growth P.density P.measurable hε).data P.kernel).flux_le P.kernel hg)

end RadiusPressure
end UniqueCFT.Selection.FiniteArm
end
