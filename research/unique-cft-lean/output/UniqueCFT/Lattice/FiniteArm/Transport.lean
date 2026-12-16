module

public import UniqueCFT.Lattice.FiniteArm.Envelope

/-!
# Lattice transport with a reserved angular mask

Apart from the positive physical transport estimate itself, the
hypotheses are the first polygon bound and scalar smallness conditions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Set MeasureTheory Real
open QFTModel.Ising3D

variable {ν : CriticalState} {P : AngularProfile} {W : ℝ → ℝ → ℝ}
  {C B K c γ r : ℝ}

/-- The angular transport estimate after averaging the two multiplier
labels. The envelope is the full relative unit arm. -/
def LatticeDerivative (ν : CriticalState) (P : AngularProfile)
    (C : ℝ) (W : ℝ → ℝ → ℝ) (K c r : ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 P.η, ∀ t,
    π/2 * (∫ z, paired (retainedReading ν P.α P.p C) (pairReading ν P.α) ε t z
      ∂labelSquare P.a P.b) + c * W ε t - K * ε ^ r * (1 + armReading ν P.α 1 t) ≤
        deriv (P.read ε) t - P.v * P.penalty ε t

theorem PolygonMean.transport (h : PolygonMean ν P.α P.p γ B)
    (hB : 0 ≤ B) (hr : Reserve P.p C P.η) (he : 0 < r)
    (hK : 0 ≤ K) (hc : 0 < c)
    (hsmall : K * P.η ^ r * envelopeCost P.α P.a P.b B ≤ π)
    (hw : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ W ε t)
    (hd : LatticeDerivative ν P C W K c r) :
    ∃ D : ℝ, Transport P (retainedReading ν P.α P.p C)
      (pairReading ν P.α) (armReading ν P.α 1) W (envelopeCost P.α P.a P.b B) D K c r := by
  obtain ⟨D,hD⟩ := plane_smoothed_pair_bound ν P.kernel
  refine ⟨D,hr.small.le,he,hc,(envelopeCost_pos _ _ _ hB).le,hK,
    (hD 0).1.trans (hD 0).2,hsmall,fun t => (hD t).2,?_,hw,?_,hd⟩
  · exact fun _ hε t _ hξ => h.dominates ν hB hr P.kernel hε t hξ
  · exact fun _ hε t => (hr.retained hε).paired_integrable ν P.kernel P.bounds.width t rfl

end UniqueCFT.Selection.FiniteArm
end
