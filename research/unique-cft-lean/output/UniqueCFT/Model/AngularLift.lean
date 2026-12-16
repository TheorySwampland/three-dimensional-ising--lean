module

public import UniqueCFT.Model.AngularInput
public import UniqueCFT.Model.FiniteArm.Lift
public import UniqueCFT.Lattice.Loop.Transport

/-! Build the angular selection input from the positive finite-arm
comparisons and the physical radius derivatives. The loss estimate is
needed only on the original bounded magnetic realizations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Selection Selection.FiniteArm Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {I : ℝ → ℝ → ℝ → ℝ}
  {P : AngularProfile} {Z : ℕ → MotionPoint → ℝ} {U : FieldLaw → ℝ → ℝ}
  {W : ℝ → ℝ → ℝ} {C δ K γ B L c J r : ℝ}

/-- A compact interval lower bound and the auxiliary envelope constants
are both consequences of the fixed-length estimates. The measured
nonnegative part Z is shared with the anchored single-wing band. -/
theorem AngularInput.of_magnetic
    (ht : UniformTangents ν n P.α P.p U) (hi : HasStripReading ν n U)
    (hα : P.α < 1/4) (hp : P.p ≤ 1/2) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hc : 0 < c)
    (hsmall : L * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (hw : ∀ ε ∈ Ioc 0 P.η, ∀ t, 0 ≤ W ε t)
    (hd : LatticeDerivative ν P C W L c (1/32))
    (hs : PartialTransport P (retainedReading ν P.α P.p C)
      (pairReading ν P.α) (armReading ν P.α 1) J r)
    (hz : WorkPart P W Z)
    (ha : ∃ (χ : ℝ × ℝ → ℝ) (B : ℝ), LabelTest χ P.a P.b B ∧
      (∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) ∧
        ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P I χ (Z i) i)) :
    Nonempty (AngularInput ν P I Z) := by
  obtain ⟨d, A, hd₀, hd₁, hA, hlate⟩ := ht.late hi P.kernel hα hr hδ hK hl
  obtain ⟨D, htransport⟩ := hb.transport hB hr (by norm_num) hL hc hsmall hw hd
  exact ⟨{ exponent := hp
           reserve := C
           residual := W
           coefficient := envelopeCost P.α P.a P.b B
           stripBound := D
           cost := L
           gain := c
           decay := 1/32
           transport := htransport
           partialCost := J
           partialDecay := r
           partials := hs
           lower := ⟨d, A, hd₀, hd₁.le, hA.le, hlate⟩
           work := hz
           band := ha }⟩

/-- The two radius derivative inputs of the lift can be supplied by
one measurement of each side of the original contact, before any
angular work has been discarded. -/
theorem AngularInput.of_pressure {G : ℝ → MotionPoint → ℝ} {H : ℝ → ℝ → ℝ}
    (ht : UniformTangents ν n P.α P.p U) (hi : HasStripReading ν n U)
    (hα : P.α < 1/4) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B)
    (h : PressureEstimate ν P C (1/32) G H)
    (hsmall : h.totalError * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (ha : ∃ (χ : ℝ × ℝ → ℝ) (B : ℝ), LabelTest χ P.a P.b B ∧
      (∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) ∧
        ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P I χ (G (P.scale i)) i)) :
    Nonempty (AngularInput ν P I (fun i => G (P.scale i))) :=
  AngularInput.of_magnetic ht hi hα h.exponent hr hδ hK hl hb hB
    h.totalError_nonneg h.positive hsmall h.residual_nonneg (h.derivative hr) h.partials h.part ha

end UniqueCFT
end
