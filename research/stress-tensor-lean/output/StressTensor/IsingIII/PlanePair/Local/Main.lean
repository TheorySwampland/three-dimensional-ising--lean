module

public import StressTensor.IsingIII.PlanePair.Basic
import UniqueCFT.Conformal.Modular.Locality.Commute
import UniqueCFT.Lattice.Planar.Canonical
import UniqueCFT.Lattice.Planar.Reading

/-! # Distant commutation for two time-translated sharp windows

The first window gives a bounded local reading and the second belongs
to the canonical disk algebra. After applying disk locality at the
relative time, a common unitary translation restores both times.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Metric

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
  {p : NormalizationTest} {a : ℕ → ℝ}
  (M : RealTime.Unit.Model μ R p)
  (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

private theorem local_record (u : Plane.trials) (n : ℕ) :
    AEStronglyMeasurable[localGerm (Plane.region u)]
      (fun ω => Plane.truncate n (Plane.Profile.standard.limit hμ u ω)) (Probe.law μ p).toMeasure :=
  (Plane.record (mem_lpMeas_iff_aestronglyMeasurable.mp
    ((Wick.traceProfile hμ).limit_local u)) n).measurable

private theorem restore_time (t s : ℝ) (u : Plane.trials) (n : ℕ) :
    (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
      (timeCut M hμ (t-s) u n) = timeCut M hμ t u n := by
  let W (b : ℝ) := GNS.translationUnitary R (b • Diamond.time)
  have he : (W (t-s)).trans (W s) = W t := by
    ext x
    change GNS.translation R (s • Diamond.time)
      (GNS.translation R ((t-s) • Diamond.time) x) = GNS.translation R (t • Diamond.time) x
    rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add, ← add_smul, add_sub_cancel]
  rw [timeCut_eq, timeCut_eq]
  change ((W (t-s)).conjStarAlgEquiv.trans (W s).conjStarAlgEquiv) _ = (W t).conjStarAlgEquiv _
  rw [← LinearIsometryEquiv.conjStarAlgEquiv_trans, he]

/-- The spacelike disk estimate for two arbitrary truncations, with
independent times in the original normalization. -/
theorem commute_distant (t s : ℝ) (u v : Plane.trials) (n m : ℕ)
    {z w : ℂ} {r : ℝ} (hr : 0 < r) (hu : Plane.region u ⊆ ball z r)
    (hv : Plane.region v ⊆ ball w r) (hd : |t-s| + 15*r < dist z w) :
    Commute (timeCut M hμ t u n) (timeCut M hμ s v m) := by
  let D := canonical (ν := ν) hμ
  let B (f : Plane.trials) (k : ℕ) :=
    Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials f)) k
  have hv' : (B v m).op ∈ D.net (ball w r) :=
    D.reading_mem isOpen_ball (nonempty_ball.mpr hr) hv (Plane.compact_region v)
      (B v m) (local_record hμ v m)
  have hu' : (B u n).op ∈ readings globalGerm (localGerm (ball z r)) (Probe.law μ p).toMeasure :=
    ⟨_, B u n, (local_record hμ u n).mono (localGerm_mono hu), rfl⟩
  have h := Wick.Locality.commutes_reading hμ M.reconstruction D hr hd hv' hu'
  have h' : Commute (timeCut M hμ (t-s) u n) (cut M hμ v m) := by
    have hp := h.symm.map M.J.conjStarAlgEquiv.symm
    change Commute (M.J.conjStarAlgEquiv.symm ((Edge.clock M.S).U (t-s) *
      (Wick.identification hμ M.reconstruction).symm.conjStarAlgEquiv (B u n).op *
      (Edge.clock M.S).U (-(t-s)))) (cut M hμ v m) at hp
    rw [M.pull_planeOp] at hp
    exact hp
  have hc := h'.map (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
  rwa [restore_time, ← timeCut_eq] at hc

end StressTensor.IsingIII.PlanePair
