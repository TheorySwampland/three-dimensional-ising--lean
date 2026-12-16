module

public import UniqueCFT.Model.AngularLift
public import UniqueCFT.Model.FiniteArm.Table
public import UniqueCFT.Lattice.Loop.ForceTest

/-! The lattice selection criterion with a concrete pair of work
readings and the actual spatial trial tables. No independently chosen
amplitude function or family of single-wing samples is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Selection Selection.FiniteArm Selection.Loop Real
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

universe u

variable {ν : CriticalState} {n : NormalizationTest} {P : AngularProfile}
    {U : FieldLaw → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {C δ K γ B F J : ℝ} {χ : ℝ × ℝ → ℝ}

/-- The measured pair of works is used both for the angular derivative
and the comparison with the physical single-wing sweep. -/
theorem AngularInput.of_tables
    (ht : UniformTables.{u} ν n P.α P.p U) (hi : HasStripReading ν n U)
    (hα : P.α < 1/4) (hr : Reserve P.p C P.η)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hl : PolygonLoss ν P.α P.p C P.η δ K)
    (hb : PolygonMean ν P.α P.p γ B) (hB : 0 ≤ B) (hγ : 2 * P.α < 1 - γ)
    (h : PressureEstimate ν P C (1/32) (pairWork ν) H)
    (hsmall : h.totalError * P.η ^ (1/32 : ℝ) * envelopeCost P.α P.a P.b B ≤ π)
    (hf : ForceControl (planeForce ν) P.η F)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hc : SectorTest P χ J) (hu : Calibrated ν P χ) :
    Nonempty (AngularInput ν P (planeForce ν) (fun i => pairWork ν (P.scale i))) :=
  AngularInput.of_pressure (ht.tangents hb P.kernel hγ hB) hi hα hr hδ hK hl hb hB h hsmall
    ⟨χ, J, hc.label, hc.nonneg, hu.bands hc hf g hη⟩

end UniqueCFT
end
