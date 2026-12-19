module

public import StressTensor.IsingIII.EvenPair.Point.Main

/-! # Exchange of the two magnetic points on the initial plane -/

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

private theorem exchange (u v : Plane.trials) :
    pair M hμ F u v = pair M hμ F v u := by
  apply (M.receiveIso hμ 0).injective
  apply Lp.ext
  filter_upwards [receive_pair M hμ F 0 u v, receive_pair M hμ F 0 v u] with ω h₁ h₂
  exact h₁.trans ((congrArg Complex.ofReal (mul_comm _ _)).trans h₂.symm)

theorem point_symm {d : ℝ} (hd : 0 < d) {X Y : Plane.Place} (hne : X ≠ Y) :
    point M hμ F d X Y = point M hμ F d Y X :=
  tendsto_nhds_unique_of_eventuallyEq
    (point_limit M hμ F hd hne) (point_limit M hμ F hd hne.symm)
    (Eventually.of_forall fun n =>
      congrArg ((timeHeat R).T d) (exchange M hμ F (window X n) (window Y n)))

end StressTensor.IsingIII.EvenPair.Point
end
