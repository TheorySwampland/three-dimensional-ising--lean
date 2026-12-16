module

public import UniqueCFT.Model.AngularRadius
public import UniqueCFT.Lattice.Loop.ArmBudget

/-! A common reserve for the motion inequality, the sharp equality
test and the two restored arms of a quiet loop. The fixed positive
steps need only produce tangents with a uniformly integrable cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Selection Selection.FiniteArm Selection.Loop Real
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {P : AngularProfile}
    {U : FieldLaw → ℝ → ℝ} {C δ K γ B F J : ℝ} {χ : ℝ × ℝ → ℝ}

theorem AngularInput.with_reserve
    (ht : UniformTangents ν n P.α P.p U) (hi : HasStripReading ν n U)
    (hα : P.α < 1/4) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B)
    (x : FilletBudget ν P C)
    (hsmall : errorCost P x.X x.A * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η)
    (hP : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (ha : FarArmBound ν P.α (2*P.η) x.c x.D x.K x.A) (hd : RadiusIdentity ν P)
    (hc : SectorTest P χ J) (hu : Calibrated ν P χ) :
    ∃ h : AngularInput ν P (planeForce ν) (fun i => pairWork ν (P.scale i)),
      h.reserve = C := by
  let b := x.pressure hr ha hP hf g hd
  obtain ⟨d, A, hd₀, hd₁, hA, hlate⟩ := ht.late hi P.kernel hα hr hδ hK hl
  obtain ⟨D, htransport⟩ := hb.transport hB hr (by norm_num) b.totalError_nonneg b.positive
    hsmall b.residual_nonneg (b.derivative hr)
  refine ⟨{ exponent := b.exponent
            reserve := C
            residual := _
            coefficient := envelopeCost P.α P.a P.b B
            stripBound := D
            cost := b.totalError
            gain := _
            decay := 1/32
            transport := htransport
            partialCost := _
            partialDecay := _
            partials := b.partials
            lower := ⟨d, A, hd₀, hd₁.le, hA.le, hlate⟩
            work := b.part
            band := ⟨χ, J, hc.label, hc.nonneg, hu.bands hc hf g ?_⟩ }, rfl⟩
  linarith only [hr.small,pi_gt_three]

end UniqueCFT
end
