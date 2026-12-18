module

public import StressTensor.Native.Shape
public import UniqueCFT.Conformal.Radial.BallMarkov

/-! Translation and dilation of one fixed window. The response is
transported by the inverse action on the exterior test. No pointwise
power law is assumed for this shaped window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Coupling (shiftLp)
open Real (log)

namespace Shape

variable {hμ : IsSubsequentialScalingLimit ν p a μ} (U : Shape hμ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x : Point 2} {r : ℝ} {G : Ambient μ}

def readAt (A : Tensor) (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) : ℝ :=
  U.eval A ⟨unplace hμ hs x r G, unplace_outside hμ hs hr hG⟩

theorem readAt_scale (A : Tensor) (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) :
    U.readAt hcf.1 A hr hG =
      ⟪shiftLp hμ x (move hcf.1 (-log r) (U.W A).val), G⟫ := by
  rw [readAt, ← U.toExteriorForm.W_outer hμ hcf, ← place_apply,
    ← (unplace hμ hcf.1 x r).inner_map_map (place _ _ _ _ _) G, unplace_place]

theorem readAt_place (A : Tensor) (x : Point 2) (hr : 0 < r) (G : Outer μ) :
    U.readAt hs A hr (place_outside hμ hs x hr G.property) = U.eval A G := by
  unfold readAt
  exact congrArg (U.eval A) (Subtype.ext (unplace_place hμ hs x r G.val))

theorem readAt_bound (A : Tensor) (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) :
    |U.readAt hcf.1 A hr hG| ≤ ‖U.W A‖ * ‖G‖ := by
  rw [U.readAt_scale hcf A hr hG]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact le_rfl

theorem readAt_traceless (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) :
    U.readAt hs 1 hr hG = 0 := U.traceless _

theorem readAt_symmetric (A : Tensor) (hr : 0 < r)
    (hG : G ∈ localSpace μ (outsideAt x r)) :
    U.readAt hs A.transpose hr hG = U.readAt hs A hr hG :=
  U.symmetric A _

end Shape
end StressTensor.Native
end
