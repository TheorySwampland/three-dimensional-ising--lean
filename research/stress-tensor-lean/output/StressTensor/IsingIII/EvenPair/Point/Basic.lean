module

public import StressTensor.IsingIII.EvenPair.Basic
public import StressTensor.IsingIII.PlanePair.Heat.Main

/-! # The two vacuum multiplications on the actual initial plane -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

def window (X : Plane.Place) (n : ℕ) : Plane.trials :=
  Plane.moveTrial X (Plane.pointTrial n)

theorem exists_pair (u v : Plane.trials) :
    ∃ x y : GNS.space R, Plane.Product (F.limit hμ v)
      (M.identification hμ (GNS.vacuum R)) (M.identification hμ x) ∧
      Plane.Product (F.limit hμ u) (M.identification hμ x) (M.identification hμ y) := by
  have h := PlanePair.heat_pair M hμ F u v one_pos (GNS.vacuum R)
  have hv : (timeHeat R).T 1 (GNS.vacuum R) = GNS.vacuum R :=
    heat_vacuum R Diamond.time time_future zero_le_one
  rwa [hv] at h

def single (v : Plane.trials) : GNS.space R :=
  (exists_pair M hμ F v v).choose

theorem pair_first (v : Plane.trials) : Plane.Product (F.limit hμ v)
    (M.identification hμ (GNS.vacuum R)) (M.identification hμ (single M hμ F v)) :=
  (exists_pair M hμ F v v).choose_spec.choose_spec.1

def pair (u v : Plane.trials) : GNS.space R :=
  (exists_pair M hμ F u v).choose_spec.choose

theorem pair_second (u v : Plane.trials) : Plane.Product (F.limit hμ u)
    (M.identification hμ (single M hμ F v)) (M.identification hμ (pair M hμ F u v)) := by
  have h := (exists_pair M hμ F u v).choose_spec.choose_spec
  rw [(pair_first M hμ F v).unique h.1]
  exact h.2

theorem pair_eq {u v : Plane.trials} {x y : GNS.space R}
    (hx : Plane.Product (F.limit hμ v)
      (M.identification hμ (GNS.vacuum R)) (M.identification hμ x))
    (hy : Plane.Product (F.limit hμ u) (M.identification hμ x) (M.identification hμ y)) :
    pair M hμ F u v = y := by
  rw [hx.unique (pair_first M hμ F v)] at hy
  exact (M.identification hμ).injective ((pair_second M hμ F u v).unique hy)

/-- Positive heat time is held fixed while the two windows shrink. -/
def point (d : ℝ) (X Y : Plane.Place) : GNS.space R :=
  limUnder atTop fun n => (timeHeat R).T d (pair M hμ F (window X n) (window Y n))

end StressTensor.IsingIII.EvenPair.Point
end
