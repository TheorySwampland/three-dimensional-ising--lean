module

public import StressTensor.IsingIII.PlanePair.Far
public import UniqueCFT.Field.Spectrum.Cluster

/-! # Removing a far translated magnetic pair by weak clustering -/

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

variable {P X : GNS.space R →L[ℂ] GNS.space R} {y : GNS.space R}

/-- The cluster limit remains valid after applying a fixed bounded
operator on the left. -/
theorem far_cluster (X : GNS.space R →L[ℂ] GNS.space R) (x y : GNS.space R) :
    Tendsto (fun r : ℝ => ⟪x, X (GNS.translation R (Plane.join 0 (far r)) y)⟫_ℂ) atTop
      (𝓝 (⟪x, X (GNS.vacuum R)⟫_ℂ * ⟪GNS.vacuum R, y⟫_ℂ)) := by
  have he := GNS.Spectrum.cluster R (a := fun r => Plane.join 0 (far r))
    (Eventually.of_forall fun _ => Plane.join_zero _ _) far_limit (X.adjoint x) y
  simpa only [ContinuousLinearMap.adjoint_inner_left] using he

/-- A remote pair with nonzero vacuum expectation can be removed from
a finite product of bounded operators. No assumption about the
orthogonal complement of the fixed space is needed. -/
theorem fixed_of_far (hn : ⟪GNS.vacuum R, y⟫_ℂ ≠ 0)
    (hp : ∀ᶠ r : ℝ in atTop, P (X (GNS.translation R (Plane.join 0 (far r)) y)) =
      X (GNS.translation R (Plane.join 0 (far r)) y)) :
    P (X (GNS.vacuum R)) = X (GNS.vacuum R) := by
  apply ext_inner_left ℂ
  intro x
  apply mul_right_cancel₀ hn
  apply tendsto_nhds_unique_of_eventuallyEq (far_cluster (P * X) x y) (far_cluster X x y)
  filter_upwards [hp] with r hr
  exact congrArg (inner ℂ x) hr

/-- A common real-time translation preserves the product relation. -/
theorem CommutesSeparated.time (hc : CommutesSeparated M hμ P)
    (ht : ∀ t, Commute P ((Edge.clock R).U t))
    (s : ℝ) {u v : Plane.trials} (huv : EvenPair.Separated u v) (n m : ℕ) :
    Commute P (timeCut M hμ s u n * timeCut M hμ s v m) := by
  rw [timeCut_eq, timeCut_eq, ← map_mul]
  have he : (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv P = P := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (GNS.translationUnitary R (s • Diamond.time)).surjective x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (ht s).eq.symm y
  have h := (hc u v huv n m).map (GNS.translationUnitary R (s • Diamond.time)).conjStarAlgEquiv
  rwa [he] at h

/-- At each of the two times in a product a translated copy of the
same auxiliary test may be placed arbitrarily far from the other tests. -/
theorem CommutesSeparated.remote (hc : CommutesSeparated M hμ P)
    (ht : ∀ t, Commute P ((Edge.clock R).U t))
    (s : ℝ) (u v : Plane.trials) (n m : ℕ) :
    ∀ᶠ r : ℝ in atTop, Commute P
      (timeCut M hμ s u n * timeCut M hμ s (Plane.moveTrial (far r) v) m) :=
  (far_separated u v).mono fun _ h => hc.time M hμ ht s h n m

end StressTensor.IsingIII.PlanePair
