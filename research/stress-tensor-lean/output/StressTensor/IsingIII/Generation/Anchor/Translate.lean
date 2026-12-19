module

public import StressTensor.IsingIII.PlanePair.Shift.Main
public import StressTensor.IsingIII.PlanePair.Far
public import UniqueCFT.Field.Spectrum.Cluster

/-! The translated square of a single truncation converges weakly on
the plane vacuum to its second moment times that vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Entropy.Planar
open scoped InnerProductSpace Topology ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem window (u : Plane.trials) (n : ℕ) :
    RecordBound (Probe.law μ p).toMeasure Coupling.globalGerm
      (fun ω => Plane.truncate n (Plane.Profile.standard.limit hμ u ω)) :=
  Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n

def square (u : Plane.trials) (n : ℕ) :=
  (window hμ u n).op * (window hμ u n).op

private theorem square_vacuum (u : Plane.trials) (n : ℕ) :
    square hμ u n (vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) =
      M.identification hμ
        ((PlanePair.cut M hμ u n * PlanePair.cut M hμ u n) (GNS.vacuum R)) := by
  rw [mul_apply_eq_comp, PlanePair.cut_apply, PlanePair.cut_apply,
    M.identification_vacuum]
  rfl

private theorem translated_square (u : Plane.trials) (n : ℕ) (y : Plane.Place) :
    square hμ (Plane.moveTrial y u) n (vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) =
      M.identification hμ (GNS.translation R (Plane.join 0 y)
        ((PlanePair.cut M hμ u n * PlanePair.cut M hμ u n) (GNS.vacuum R))) := by
  rw [square_vacuum M hμ, ← PlanePair.shift_cut, ← map_mul,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← GNS.translationUnitary_neg,
    GNS.translationUnitary_vacuum, GNS.translationUnitary_apply]

include M in
theorem far_square (u : Plane.trials) (n : ℕ)
    (x : Space Coupling.globalGerm (Probe.law μ p).toMeasure) :
    let Ω := vacuum Coupling.globalGerm (Probe.law μ p).toMeasure
    Tendsto (fun r => ⟪x, square hμ (Plane.moveTrial (PlanePair.far r) u) n Ω⟫_ℂ) atTop
      (𝓝 (⟪x, Ω⟫_ℂ * ⟪(window hμ u n).op Ω, (window hμ u n).op Ω⟫_ℂ)) := by
  dsimp only
  obtain ⟨x, rfl⟩ := (M.identification hμ).surjective x
  have ho : (window hμ u n).op (vacuum Coupling.globalGerm (Probe.law μ p).toMeasure) =
      M.identification hμ (PlanePair.cut M hμ u n (GNS.vacuum R)) := by
    rw [PlanePair.cut_apply, M.identification_vacuum]
    rfl
  simp_rw [translated_square M hμ, ho, ← M.identification_vacuum hμ,
    LinearIsometryEquiv.inner_map_map]
  have hv : ⟪GNS.vacuum R,
      (PlanePair.cut M hμ u n * PlanePair.cut M hμ u n) (GNS.vacuum R)⟫_ℂ =
      ⟪PlanePair.cut M hμ u n (GNS.vacuum R), PlanePair.cut M hμ u n (GNS.vacuum R)⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, (PlanePair.cut_selfAdjoint M hμ u n).star_eq]
  rw [← hv]
  exact GNS.Spectrum.cluster R (a := fun r => Plane.join 0 (PlanePair.far r))
    (Eventually.of_forall fun _ => Plane.join_zero _ _) PlanePair.far_limit x _

end StressTensor.IsingIII.Generation.Anchor
end
