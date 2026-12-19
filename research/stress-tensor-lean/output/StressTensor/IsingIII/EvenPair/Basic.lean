module

public import StressTensor.IsingIII.RealTime.Unit.Plane
public import UniqueCFT.Conformal.Magnetic.HeatProbe
public import UniqueCFT.Conformal.Domain.PlaneProduct

/-! The two magnetic legs are evaluated on the actual initial plane.
Both multiplications refer to their natural graph, with no extension
by zero. Point windows are shrunk only after their centers are fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (P : GNS.space R →L[ℂ] GNS.space R)

/-- The closed supports fit in two balls whose closures are separated. -/
def Separated (u v : Plane.trials) : Prop :=
  ∃ (z w : ℂ) (r s : ℝ), 0 < r ∧ 0 < s ∧ r+s < dist z w ∧
    Plane.region u ⊆ Metric.ball z r ∧ Plane.region v ⊆ Metric.ball w s

/-- A centered vector fixed by P detects a positive-time pair of
concentrating magnetic windows. This excludes the vacuum projection. -/
def Nonzero : Prop :=
  ∀ X Y : Plane.Place, X ≠ Y → ∀ x y : ℕ → GNS.space R,
    (∀ n, Plane.Product (F.limit hμ (Plane.moveTrial Y (Plane.pointTrial n)))
      (M.identification hμ (GNS.vacuum R)) (M.identification hμ (x n))) →
    (∀ n, Plane.Product (F.limit hμ (Plane.moveTrial X (Plane.pointTrial n)))
      (M.identification hμ (x n)) (M.identification hμ (y n))) →
    ∃ (ξ : GNS.space R) (t : ℝ), 0 < t ∧ P ξ = ξ ∧ ⟪ξ,GNS.vacuum R⟫_ℂ = 0 ∧
      ¬ Tendsto (fun n => ⟪ξ,(timeHeat R).T t (y n)⟫_ℂ) atTop (𝓝 0)

/-- Two successive plane multiplications, starting from the actual vacuum. -/
def FixesSeparated : Prop :=
  ∀ (u v : Plane.trials), Separated u v → ∀ x y : GNS.space R,
    Plane.Product (F.limit hμ v) (M.identification hμ (GNS.vacuum R)) (M.identification hμ x) →
    Plane.Product (F.limit hμ u) (M.identification hμ x) (M.identification hμ y) →
    P y = y

end StressTensor.IsingIII.EvenPair
end
