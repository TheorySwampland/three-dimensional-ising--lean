module

public import UniqueCFT.Geometry.Sector.Frame
public import UniqueCFT.Conformal.Spectrum.CompletedKinematics
public import UniqueCFT.Conformal.Spectrum.RotationAction
import Mathlib.Tactic.Ring

/-! The inverse-radius coordinate change is implemented by physical
Wightman symmetries. In particular, a four-corner identity in the new
frame pulls back to the same identity on the original completed net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge Geometry.Sector Geometry.Pulse Set
open GNS.Spectrum UniqueCFT.Modular.Bisognano UniqueCFT.Modular.Inclusion

theorem turn_neg_one (p : Point) : SpatialRotation.turn (-1) p = halfTurn p := by
  rw [SpatialRotation.coordinates]
  ext <;> simp [rotation_apply, position, time, ofSpaceTime, halfTurn] <;> ring

def frameMotion (R : WightmanFamily 2) (m : ℝ) : Motion (GNS.space R) :=
  SpatialRotation.unitary R (-1) * (weyl R).op 0 (-m)

theorem frame_vacuum (R : WightmanFamily 2) (m : ℝ) :
    frameMotion R m (GNS.vacuum R) = GNS.vacuum R := by
  change SpatialRotation.unitary R (-1) ((weyl R).op 0 (-m) (GNS.vacuum R)) = _
  rw [vacuum_weyl, SpatialRotation.vacuum_fixed]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {m : ℝ} {F G : Profile}

theorem frame_region (m : ℝ) (S : Set Point) :
    conjugate (frameMotion R m) ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (frame m '' S) := by
  apply Completion.conjugate_net (N := (ground hμ hR).net) (e := frame m)
  · intro x y
    rw [frame_apply, frame_apply, ← turn_neg_one, ← turn_neg_one,
      ← SpatialRotation.spacelike_turn]
    exact (nullMove_spacelike _ _ _ _ _).symm
  · intro U _
    change conjugate _ (Edge.localAlg R (Diamond.nullFrame ⁻¹' U)) =
      Edge.localAlg R (Diamond.nullFrame ⁻¹' (frame m '' U))
    rw [frameMotion, conjugate_mul, weyl_image, SpatialRotation.image, image_image]
    simp only [turn_neg_one]
    rfl

theorem frame_cone (h : FrameChange m F G) :
    conjugate (frameMotion R m) ((completedGround hμ hR).net.alg (cone F)) =
      (completedGround hμ hR).net.alg (cone G) := by
  rw [frame_region hμ hR, h.image]

abbrev coneBoost (F : Profile) (r : ℝ) : Motion (GNS.space R) :=
  boostAt (GNS.vacuum R) ((completedGround hμ hR).net.alg (cone F)) r

theorem frame_boost (h : FrameChange m F G) {r : ℝ} (hr : 0 < r) :
    coneBoost hμ hR G r =
      frameMotion R m * coneBoost hμ hR F r * (frameMotion R m)⁻¹ := by
  unfold coneBoost
  rw [← frame_cone hμ hR h]
  exact (canonical (GNS.vacuum R)).covariant _ _ (frame_vacuum R m) r hr

variable {A B C D A' B' C' D' : Profile}

private theorem pull_four {X : Type*} [Group X] {a b c d a' b' c' d' g : X}
    (ha : a' = g*a*g⁻¹) (hb : b' = g*b*g⁻¹)
    (hc : c' = g*c*g⁻¹) (hd : d' = g*d*g⁻¹)
    (h : a'*b' = c'*d') : a*b = c*d := by
  rw [ha, hb, hc, hd] at h
  simp only [mul_assoc, inv_mul_cancel_left] at h
  exact mul_right_cancel (by simpa only [← mul_assoc] using mul_left_cancel h :
    a*b*g⁻¹ = c*d*g⁻¹)

theorem frame_four (ha : FrameChange m A A') (hb : FrameChange m B B')
    (hc : FrameChange m C C') (hd : FrameChange m D D')
    (h : ∀ r : ℝ, 0 < r → coneBoost hμ hR A' r * coneBoost hμ hR B' r⁻¹ =
      coneBoost hμ hR C' r * coneBoost hμ hR D' r⁻¹) :
    ∀ r : ℝ, 0 < r → coneBoost hμ hR A r * coneBoost hμ hR B r⁻¹ =
      coneBoost hμ hR C r * coneBoost hμ hR D r⁻¹ :=
  fun r hr => pull_four (frame_boost hμ hR ha hr) (frame_boost hμ hR hb (inv_pos.mpr hr))
    (frame_boost hμ hR hc hr) (frame_boost hμ hR hd (inv_pos.mpr hr)) (h r hr)

end UniqueCFT.Modular.Sector
end
