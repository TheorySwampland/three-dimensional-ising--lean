module

public import UniqueCFT.Model.Loop.ForwardMotion
public import UniqueCFT.Geometry.Roll.ExteriorFrame
import Mathlib.Tactic.Linarith

/-! A local disk automorphism tending strongly to the identity.
One fixed inversion, whose pole is far from every testing window,
conjugates the nonlinear part to a small translation. No continuity
of an arbitrarily chosen family of inversion operators is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Pulse Geometry.Wedge Geometry.Pulse Geometry.Roll Spectrum Filter Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {w : ℕ → ℝ}
    {R : WightmanFamily 2} {Δ y : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p w μ) (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ) {E : Set ℂ}

def skewMotion (U : Motion (space R)) (y : ℝ) : Motion (space R) :=
  planarShift R (b y) * (Diamond.dilationUnitary hR hs (a y) *
    (U⁻¹ * (planarShift R (-(u y:ℂ)) * U)))

theorem skewMotion_limit (U : Motion (space R)) :
    ToIdentity (skewMotion hR hs U) (𝓝[>] 0) := by
  have ht : Tendsto (fun y => (b y:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp b_limit
  have hu : Tendsto (fun y => -(u y:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp u_limit).neg
  refine (planarShift_limit R ht).mul ((strength_scale hR hs a_limit).mul ?_)
  intro x
  have hl := (U.symm.continuous.tendsto (U x)).comp (planarShift_limit R hu (U x))
  rw [LinearIsometryEquiv.symm_apply_apply] at hl
  exact hl

include hs in
theorem frame_unitary : ∃ U : Motion (space R),
    ∀ T : Set ℂ, IsOpen T → T ⊆ closedBall 0 30 →
      planeNet (completedGround hμ hR).net (frame '' T) =
        conjugate U (planeNet (completedGround hμ hR).net T) := by
  obtain ⟨U,_,he⟩ := reconstructed_fractional hμ hR hs 0 1 1 32 (by norm_num)
  refine ⟨U,fun T ho ht => ?_⟩
  have hf := he T ho (isBounded_closedBall.subset ht) (fun _ hz => by
      rw [one_mul]
      exact frame_den (closure_minimal ht isClosed_closedBall hz))
  simp only [zero_mul,zero_add,one_mul] at hf
  exact hf

theorem skewMotion_image {U : Motion (space R)}
    (hU : ∀ T : Set ℂ, IsOpen T → T ⊆ closedBall 0 30 →
      planeNet (completedGround hμ hR).net (frame '' T) =
        conjugate U (planeNet (completedGround hμ hR).net T))
    (hy : y ∈ Ioo 0 (1/65536)) (ho : IsOpen E) (ht : E ⊆ closedBall 0 20) :
    conjugate (skewMotion hR hs U y) (planeNet (completedGround hμ hR).net E) =
      planeNet (completedGround hμ hR).net (g (-y) '' E) := by
  have ht' := ht.trans (closedBall_subset_closedBall (show (20:ℝ) ≤ 30 by norm_num))
  have he : (fun z : ℂ => z + -(u y:ℂ)) '' (frame '' E) = frame '' (skew y '' E) := by
    rw [image_image,image_image]
    exact image_congr fun _ hz => (frame_skew hy (ht hz)).symm
  have hv := skew_open hy ho ht
  have hp : IsOpen ((fun z => a y • z) '' (skew y '' E)) :=
    (Homeomorph.smulOfNeZero (a y) (a_pos hy).ne').isOpenMap _ hv
  rw [skewMotion,conjugate_mul,conjugate_mul,conjugate_mul,conjugate_mul,
    ← hU E ho ht',planarShift_image hμ hR _ (frame_open ho ht'),he,
    hU _ hv (skew_bound hy ht),conjugate_inv,strength_image hμ hR hs (a_pos hy) hv,
    planarShift_image hμ hR _ hp,image_image,image_image]
  exact congrArg _ (image_congr fun _ hz => affine_skew hy (ht hz))

end UniqueCFT.GNS
end
