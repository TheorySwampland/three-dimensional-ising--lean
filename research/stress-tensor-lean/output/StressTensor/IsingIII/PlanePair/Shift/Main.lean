module

public import StressTensor.IsingIII.PlanePair.Shift.Trial

/-! # Translation covariance of bounded plane multipliers -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open scoped Topology

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

private theorem identification_shift_ae (y : Plane.Place) (x : GNS.space R) :
    (M.identification hμ (GNS.translationUnitary R (Plane.join 0 y) x)).val
      =ᵐ[(Probe.law μ p).toMeasure] fun ω =>
        (M.identification hμ x).val (Coupling.shift (Plane.join 0 y) ω) := by
  rw [GNS.translationUnitary_apply, M.identification_apply, M.translation,
    Wick.identification_spatial]
  exact Lp.coeFn_compMeasurePreserving _ (Coupling.shift_preserving hμ _)

private theorem cut_value_ae (u : Plane.trials) (n : ℕ) (x : GNS.space R) :
    (M.identification hμ (cut M hμ u n x)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => (Plane.truncate n (((Wick.traceProfile hμ).onTrials u).val ω) : ℂ) *
        (M.identification hμ x).val ω := by
  rw [cut_apply]
  exact (Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u))
    n).op_ae _

/-- Conjugation by a spatial translation acts on the plane window itself,
at the original truncation level. -/
theorem shift_cut (y : Plane.Place) (u : Plane.trials) (n : ℕ) :
    (GNS.translationUnitary R (Plane.join 0 y)).conjStarAlgEquiv (cut M hμ u n) =
      cut M hμ (Plane.moveTrial y u) n := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (GNS.translationUnitary R (Plane.join 0 y)).surjective z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  apply (M.identification hμ).injective
  apply UniqueCFT.Entropy.Planar.eq_of_ae
  refine (identification_shift_ae M hμ y _).trans ?_
  refine ((Coupling.shift_preserving hμ (Plane.join 0 y)).quasiMeasurePreserving.ae_eq_comp
    (cut_value_ae M hμ u n x)).trans ?_
  refine EventuallyEq.trans ?_ (cut_value_ae M hμ (Plane.moveTrial y u) n _).symm
  filter_upwards [shift_trial_ae hμ y u, identification_shift_ae M hμ y x] with ω hu hx
  simp only [Function.comp_apply, hu, hx]

private theorem commute_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U V : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) (h : U * V = V * U) :
    U.conjStarAlgEquiv (V.conjStarAlgEquiv A) = V.conjStarAlgEquiv (U.conjStarAlgEquiv A) := by
  have step (W Z : E ≃ₗᵢ[ℂ] E) :
      W.conjStarAlgEquiv (Z.conjStarAlgEquiv A) = (W * Z).conjStarAlgEquiv A := rfl
  rw [step U V, step V U, h]

/-- Spatial transport commutes with translating the plane in real time. -/
theorem shift_timeCut (y : Plane.Place) (t : ℝ) (u : Plane.trials) (n : ℕ) :
    (GNS.translationUnitary R (Plane.join 0 y)).conjStarAlgEquiv (timeCut M hμ t u n) =
      timeCut M hμ t (Plane.moveTrial y u) n := by
  rw [timeCut_eq, timeCut_eq, ← shift_cut M hμ y u n]
  refine commute_conj _ _ _ ?_
  rw [← GNS.translationUnitary_add, ← GNS.translationUnitary_add, add_comm]

end StressTensor.IsingIII.PlanePair
