module

public import StressTensor.Native.Data
import UniqueCFT.Analysis.HarmonicProfile

/-! The measured value against a remote magnetic reading is determined
by the unit-radius response. It is independent of the intervening
radius throughout the gap. -/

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
open KernelScale Shear Submodule

variable {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hs : IsScaleCovariant μ Δ} {x : Point 2} {r R : ℝ} {G : Ambient μ}

theorem outside_ball (hG : G ∈ space μ {y | r < dist y x}) :
    G ∈ localSpace μ (outsideAt x r) := by
  refine localSpace_mono μ ?_ hG
  intro y hy
  change r < dist y x at hy
  rw [dist_eq_norm] at hy
  exact hy.trans_le (UniqueCFT.norm_le_euclidean_radius _)

namespace Response

variable (P : Response hμ hs) (hcf : IsConformalField μ Δ) (Q : Response hμ hcf.1)

/-- The unprojected round prediction. -/
def round (x : Point 2) (r : ℝ) (A : Tensor) : Ambient μ :=
  shiftLp hμ x (profile hs (P.W A) r)

/-- The local response at x evaluated on an exterior magnetic reading
via transport of the test to the unit ball. -/
def readAt (A : Tensor) (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) : ℝ :=
  (r^3)⁻¹ * P.eval A ⟨unplace hμ hs x r G, unplace_outside hμ hs hr hG⟩

theorem round_eq (x : Point 2) (r : ℝ) (A : Tensor) :
    P.round x r A = (r^3)⁻¹ • place hμ hs x r (P.W A).val := by
  rw [round, profile, map_smul, place_apply]

theorem round_mem (x : Point 2) (hr : 0 < r) (A : Tensor) :
    P.round x r A ∈ sphereAt μ x r := by
  rw [round_eq]
  apply Submodule.smul_mem
  exact ⟨place_inside hμ hs x hr (below_inside μ (P.W A).property),
    place_outside hμ hs x hr (below_outside μ (P.W A).property)⟩

theorem readAt_round (A : Tensor) (hr : 0 < r) (hG : G ∈ localSpace μ (outsideAt x r)) :
    Q.readAt A hr hG = ⟪Q.round x r A,G⟫ := by
  rw [readAt, ← Q.toExteriorForm.W_outer hμ hcf, round_eq, real_inner_smul_left,
    ← (unplace hμ hcf.1 x r).inner_map_map (place _ _ _ _ _) G, unplace_place]

theorem readAt_stress (V : Point 2 → ℝ → Ambient μ) (A : Tensor) (hr : 0 < r)
    (hG : G ∈ space μ {y | r < dist y x}) :
    Q.readAt A hr (outside_ball hG) = ⟪(Q.data V).stress x r A,G⟫ := by
  rw [Q.readAt_round hcf, Q.stress_inner V x r A hG]
  rfl

theorem readAt_grow (A : Tensor) (hr : 0 < r) (hb : r ≤ R)
    (hG : G ∈ localSpace μ (outsideAt x R)) :
    Q.readAt A hr (show G ∈ localSpace μ (outsideAt x r) from
      localSpace_mono μ (fun _ hy => lt_of_le_of_lt hb hy) hG) =
      Q.readAt A (hr.trans_le hb) hG := by
  have hg : shiftLp hμ (-x) G ∈ localSpace μ (outside R) :=
    unshift_mem hμ x (V := outside R) hG
  rw [Q.readAt_round hcf, Q.readAt_round hcf, round, round,
    ← (shiftLp hμ (-x)).inner_map_map _ G, shiftLp_add, neg_add_cancel, shiftLp_zero,
    ← (shiftLp hμ (-x)).inner_map_map (shiftLp hμ x _) G, shiftLp_add, neg_add_cancel,
    shiftLp_zero, ← predict_inner (profile _ _ r) hg,
    predict_profile hμ hcf (Q.W_mode hcf A) hr hb]

end Response
end StressTensor.Native
end
