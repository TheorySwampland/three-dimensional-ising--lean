module

public import StressTensor.IsingIII.Generation.Reduction
public import StressTensor.IsingIII.RealTime.Joint.Locality

/-! The orthogonal projection for the actual magnetic witness fixes
the vacuum, commutes with physical translations and positive heat,
and reduces the stress smearings on the common smooth domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField WightmanFamily)
open scoped Topology InnerProductSpace SchwartzMap
open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)

/-- All tests and all products are taken in the given Wightman space. -/
abbrev P := projection (D.joint M) stressLabel

theorem P_star : IsSelfAdjoint (P D M) :=
  (projection_star (D.joint M) stressLabel).2

theorem P_idem (x : GNS.space R) : P D M (P D M x) = P D M x :=
  (projection_iff _ _).mpr (projection_mem _ _ _)

theorem P_vacuum : P D M (GNS.vacuum R) = GNS.vacuum R :=
  projection_vacuum (D.joint M) stressLabel

theorem P_contract (x : GNS.space R) : ‖P D M x‖ ≤ ‖x‖ := by
  let _ : CompleteSpace (space (D.joint M) stressLabel) :=
    (space_closed _ _).completeSpace_coe
  exact (space (D.joint M) stressLabel).norm_starProjection_apply_le x

theorem P_translation (v : Point 2) (x : GNS.space R) :
    P D M (GNS.translation R v x) = GNS.translation R v (P D M x) := by
  have hv (u : Point 2) : PreservesWords (D.joint M) stressLabel (GNS.translationUnitary R u) :=
    preserves_translation _ _ (D.joint_preserves M u).vacuum
      (fun i j => D.joint_translates M u (stressLabel i j))
  have hu := hv (-v)
  rw [GNS.translationUnitary_neg] at hu
  exact (hv v).commutes hu x

theorem P_time : Diamond.Domain.PreservesTime (evolution R) (P D M) :=
  fun t x => P_translation D M (t • Diamond.time) x

theorem P_clock (t : ℝ) : Commute (P D M) ((Edge.clock R).U t) :=
  ContinuousLinearMap.ext (P_time D M t)

theorem P_heat {t : ℝ} (ht : 0 ≤ t) (x : GNS.space R) :
    P D M ((timeHeat R).T t x) = (timeHeat R).T t (P D M x) := by
  let hs := positiveSpectrum R Diamond.time time_future
  refine ((upper hs x).map (P D M) (P_contract D M)).unique
    (upper hs (P D M x)) (fun r => ?_)
    (show 0 ≤ (Diamond.Domain.vertical t).im by simpa using ht)
  rw [continuation_real, continuation_real]
  exact P_time D M r x

theorem P_domain (x : (D.joint M).domain) : P D M x.val ∈ (D.joint M).domain :=
  PointMatrix.smooth_map (P_time D M) x.property

theorem P_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) {x : GNS.space R} (hx : Smooth R x) :
    P D M (D.stress M i j f x) = D.stress M i j f (P D M x) :=
  projection_act _ stressLabel (D.joint_regular M) (fun _ _ => rfl)
    (P_domain D M) i j f ⟨x,hx⟩

theorem P_heat_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) {t : ℝ} (ht : 0 ≤ t) :
    P D M ((timeHeat R).T t (D.stress M i j f (GNS.vacuum R))) =
      (timeHeat R).T t (D.stress M i j f (GNS.vacuum R)) := by
  have hv : Smooth R (GNS.vacuum R) := GNS.vector_smooth R Diamond.time []
  rw [P_heat D M ht, P_stress D M i j f hv, P_vacuum]

end StressTensor.IsingIII.Generation
end
