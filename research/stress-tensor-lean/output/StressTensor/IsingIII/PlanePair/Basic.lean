module

public import StressTensor.IsingIII.EvenPair.Basic
public import StressTensor.IsingIII.RealTime.Unit.Generation
public import UniqueCFT.Conformal.Domain.TraceActual

/-! # Bounded odd windows on the magnetic plane -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

/-- Bounded real odd truncation of a sharp plane magnetic window,
transported to the original vacuum Hilbert space. -/
def cut (u : Plane.trials) (n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  (M.identification hμ).symm.conjStarAlgEquiv
    (Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n).op

def timeCut (s : ℝ) (u : Plane.trials) (n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  (Edge.clock R).U s * cut M hμ u n * (Edge.clock R).U (-s)

def CommutesSeparated (P : GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∀ u v, EvenPair.Separated u v → ∀ n m, Commute P (cut M hμ u n * cut M hμ v m)

theorem cut_apply (u : Plane.trials) (n : ℕ) (x : GNS.space R) :
    M.identification hμ (cut M hμ u n x) =
      (Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n).op
        (M.identification hμ x) :=
  (M.identification hμ).apply_symm_apply _

theorem cut_selfAdjoint (u : Plane.trials) (n : ℕ) : IsSelfAdjoint (cut M hμ u n) := by
  let B := Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n
  let V := (M.identification hμ).symm.conjStarAlgEquiv
  exact (V.map_star' B.op).symm.trans (congrArg V B.selfAdjoint.star_eq)

theorem timeCut_eq (s : ℝ) (u : Plane.trials) (n : ℕ) :
    timeCut M hμ s u n =
      (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv (cut M hμ u n) :=
  M.planeOp_eq hμ s _

theorem timeCut_selfAdjoint (s : ℝ) (u : Plane.trials) (n : ℕ) :
    IsSelfAdjoint (timeCut M hμ s u n) := by
  rw [timeCut_eq]
  let V := (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
  exact (V.map_star' _).symm.trans (congrArg V (cut_selfAdjoint M hμ u n).star_eq)

end StressTensor.IsingIII.PlanePair
