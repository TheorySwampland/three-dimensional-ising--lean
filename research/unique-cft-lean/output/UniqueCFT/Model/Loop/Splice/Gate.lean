module

public import UniqueCFT.Model.Loop.Splice.Bound
public import UniqueCFT.Lattice.Loop.Splice.Select
public import UniqueCFT.Model.Loop.Regular
import UniqueCFT.Model.Loop.BentDisk

/-! The two-station disk transfer needs the intermediate duality
statements of just one transverse cut. The outer exactness at the
original window is among its opening conditions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Curve Splice
open Filter MeasureTheory Set Real Metric Narrow GNS.Spectrum Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {g : Anchor.Bend} {r b L ρ δ : ℝ}

theorem splice_gate (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (k : Splice.Aperture g r b L ρ δ)
    (ha : AtRadius ν t (GNS.unitContact hμ hR) ρ)
    (he : Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      k.plan.gate (ball 0 r) (Splice.head g r b) (Splice.tail g r b L)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 r)
      (Splice.tail g r b L) (Splice.head g r b) := by
  have hw := compact_windows g k.reserve.pos b L
  refine h.regular_transfer hα hw ((CurveCover.sphere 0 r).mono frontier_ball_subset_sphere)
    (tail_curve _ k.reserve.pos _ _) (head_curve _ k.reserve.pos _) ?_ (k.regular ha he)
  have hx := (show Gate.Conditions _ _ k.plan.gate.inner _ _ _ from he).opening.full
  rw [hw.base.interior_eq,hw.left.interior_eq,hw.right.interior_eq] at hx
  exact hx.swap

end UniqueCFT.FixedArmLimit
end
