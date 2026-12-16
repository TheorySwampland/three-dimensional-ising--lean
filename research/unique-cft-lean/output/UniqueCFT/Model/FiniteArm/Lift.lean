module

public import UniqueCFT.Model.FiniteArm.Tangent
public import UniqueCFT.Lattice.FiniteArm.Transport

/-!
# Lifting positive fixed-length inequalities to the angular profile

The order of quantifiers is essential. The constants for the pulse
comparison may depend on the bound on the smoothed base slope, but
neither on the limiting magnetic law nor on the aperture of the lift.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- The uniform finite-arm input for all bounded realizations on the
original lattice. -/
def UniformTangents (ν : CriticalState) (φ : NormalizationTest) (α p : ℝ)
    (I : FieldLaw → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (P : Costs) (A B : ℝ) (N : ℕ), 4 ≤ A ∧ 0 ≤ B ∧
    ∀ (u : ℕ → ℝ) (μ : FieldLaw), Tendsto u atTop atTop →
      IsSubsequentialScalingLimit ν φ (fun j => exp (-(u j))) μ →
      (∀ j, baseReading ν α p (u j) ≤ M) →
      ∃ F G, Tangent ν P α A B N u F (I μ) G

variable {ν : CriticalState} {φ : NormalizationTest} {I : FieldLaw → ℝ → ℝ}
  {α p C η δ K : ℝ}

/-- First estimate of the lift. The deficit is evaluated at the actual
weighted slope and the actual smoothed lattice strip reading. -/
theorem UniformTangents.late (h : UniformTangents ν φ α p I) (hi : HasStripReading ν φ I)
    (hα : 0 < α) (hα' : α < 1/4) (hr : Reserve p C η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν α p C η δ K) :
    ∃ q M : ℝ, 0 < q ∧ q < 1/32 ∧ 0 < M ∧
      LateLower (fun ε t => retainedReading ν α p C ε t - pairReading ν α t) η M q := by
  obtain ⟨D,hD⟩ := plane_smoothed_pair_bound ν hα
  have hd : 0 ≤ D := (hD 0).1.trans (hD 0).2
  obtain ⟨P,A,B,N,hA,hB,ht⟩ := h (2*(D+1)) (by positivity)
  refine magnetic_lower (P := P) (N := N) (K := K*(1+2*(D+1))) hi hα ?_
    hα' hA hB hr.width hr.small hδ (by positivity) (hr.reading_antitone ν hα) ?_
  · intro ε he t μ hu hμ hs
    exact ht t μ hu hμ (fun j => hr.base_bounded ν hα he (hD _).2 (hs j))
  · exact fun _ he _ hv t hs => hl.secant ν hK hr hα he hv (hD t).2 hs

variable {P : AngularProfile} {W : ℝ → ℝ → ℝ} {γ B L c : ℝ}

/-- Both lift estimates, retaining the dissipation coefficient in the
directional derivative. In particular the same exponent works for the
deficit bound on every compact multiplier interval. -/
theorem UniformTangents.lift (h : UniformTangents ν φ P.α P.p I)
    (hi : HasStripReading ν φ I) (hα : P.α < 1/4) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hc : 0 < c)
    (hsmall : L * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (hw : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ W ε t)
    (hd : LatticeDerivative ν P C W L c (1/32)) :
    ∃ q M H : ℝ, 0 < q ∧ q < 1/32 ∧ 0 < M ∧
      LateLower (fun ε t => retainedReading ν P.α P.p C ε t - pairReading ν P.α t)
        P.η M q ∧ MovingLower P W c H q := by
  obtain ⟨q,M,hq,hq',hM,hm⟩ := h.late hi P.kernel hα hr hδ hK hl
  obtain ⟨_,hT⟩ := hb.transport hB hr (by norm_num) hL hc hsmall hw hd
  exact ⟨q,M,_,hq,hq',hM,hm,hT.motion hm hM.le hq hq'.le⟩

end UniqueCFT.Selection.FiniteArm
end
