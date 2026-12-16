module

public import UniqueCFT.Model.AngularTable
public import UniqueCFT.Lattice.Loop.ForceParameter

/-! Physical construction of the angular input. Only the finite-arm
sector estimate and the two radius identities are used for radial
differentiation. They are separate from the fixed-angle endpoint
calibration and the polygonal finite-arm trials. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Selection Selection.FiniteArm Selection.Loop Real
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

universe u

variable {ν : CriticalState} {n : NormalizationTest} {P : AngularProfile}
    {U : FieldLaw → ℝ → ℝ} {C δ K γ B F J : ℝ} {χ : ℝ × ℝ → ℝ}

theorem AngularInput.of_radius
    (ht : UniformTables.{u} ν n P.α P.p U) (hi : HasStripReading ν n U)
    (hα : P.α < 1/4) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B) (hγ : 2 * P.α < 1 - γ)
    (x : FilletBudget ν P C)
    (hsmall : errorCost P x.X x.A * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hP : P.U = loopProfile (planeEntropy ν) (planeForce ν))
    (ha : FarArmBound ν P.α (2*P.η) x.c x.D x.K x.A) (hd : RadiusIdentity ν P)
    (hc : SectorTest P χ J) (hu : Calibrated ν P χ) :
    Nonempty (AngularInput ν P (planeForce ν) (fun i => pairWork ν (P.scale i))) :=
  AngularInput.of_tables ht hi hα hr hδ hK hl hb hB hγ
    (x.pressure hr ha hP hf g hd) hsmall hf g hη hc hu

end UniqueCFT
end
