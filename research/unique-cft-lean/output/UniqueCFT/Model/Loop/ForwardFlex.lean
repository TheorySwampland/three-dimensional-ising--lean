module

public import UniqueCFT.Model.Loop.ForwardGuard
public import UniqueCFT.Model.Loop.ForwardGroup
public import UniqueCFT.Lattice.Roll.ForwardFlex

/-! Moving only the two transverse thresholds leaves the terminal
groups and the pure opening duality unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {ξ t : ℕ → ℝ} {R : WightmanFamily 2} {α η ρ c a b : ℝ} {U V : Set ℂ}
    {hμ : IsSubsequentialScalingLimit ν p ξ μ} {hR : IsWightmanReconstruction μ R}
    (q : Twin η ρ U V) (h : q.rail.Bend a b)

theorem flex_inner_wing (i : Bool) :
    (q.rail.flex h).gate.inner.wing i = q.rail.gate.inner.wing i :=
  congrArg interior (Curve.LineCut.flex_wing h i)

theorem flex_inner_joint : (q.rail.flex h).gate.inner.joint = joint η ρ := q.inner_joint

theorem flex_inner_base (k : ℕ) :
    (q.rail.flex h).gate.inner.base k = port η ρ (ray k) := q.inner_base k

theorem flex_inner_piece (i : Bool) (k : ℕ) :
    (q.rail.flex h).gate.inner.piece i k = halfPort η ρ (ray k) i := q.inner_piece i k

theorem flex_opening_dual (hc : 0 < c) (hu : IsOpen U) (hv : IsOpen V)
    (hp : Prepared (planeNet (completedGround hμ hR).net) η c ρ)
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V) :
    Curve.Gate.OpeningDual (planeNet (completedGround hμ hR).net)
      (q.rail.flex h).gate.inner (ball 0 1) U V := by
  have hd := q.opening_dual hc hu hv hp he
  refine ⟨?_,?_,?_,hd.hole,hd.opened,hd.full⟩
  · intro i
    rw [q.flex_inner_wing h]
    exact hd.wing _
  · rw [q.flex_inner_wing h]
    exact hd.left
  rw [q.flex_inner_wing h]
  exact hd.right

theorem flex_guard_exact (f : FixedArmLimit hμ hR α t)
    (ha : AtRadius ν t (GNS.unitContact hμ hR) ρ) (hc : 0 < c)
    (hu : IsOpen U) (hv : IsOpen V)
    (cu : CurveCover (frontier U)) (cv : CurveCover (frontier V))
    (hp : Prepared (planeNet (completedGround hμ hR).net) η c ρ)
    (hb : Curve.Exact (planeNet (completedGround hμ hR).net) (guardBase η ρ true))
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V)
    (i : Bool) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      ((q.rail.flex h).gate.inner.joint ∪ (q.rail.flex h).gate.inner.wing i) := by
  rw [q.flex_inner_wing h]
  exact q.guard_exact f ha hc hu hv cu cv hp hb he i

end UniqueCFT.Geometry.Roll.Twin
end
