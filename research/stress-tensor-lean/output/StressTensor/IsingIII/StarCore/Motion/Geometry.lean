module

public import StressTensor.IsingIII.StarCore.Motion.Basic

/-! Geometry of the generated double cones. Each spacetime transformation
extends to a global homeomorphism, including for a tilted Lorentz frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.Foundation.Minkowski Matrix

namespace LorentzMotion

variable {L : Matrix (Fin 3) (Fin 3) ℝ}

theorem inverse (hL : IsProperOrthochronous L) : metricAdjoint L * L = 1 := by
  calc
    metricAdjoint L * L = metric ℝ 2 * (Lᵀ * metric ℝ 2 * L) := by
      simp only [metricAdjoint, Matrix.mul_assoc]
    _ = metric ℝ 2 * metric ℝ 2 := by rw [hL.1.1]
    _ = 1 := by
      rw [metric, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      split <;> simp

def physical (hL : IsProperOrthochronous L) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { L.toLin' with
      invFun := (metricAdjoint L).toLin'
      left_inv := fun x => by
        change metricAdjoint L *ᵥ (L *ᵥ x) = _
        rw [mulVec_mulVec, inverse hL, one_mulVec]
      right_inv := fun x => by
        change L *ᵥ (metricAdjoint L *ᵥ x) = _
        rw [mulVec_mulVec, mul_eq_one_comm.mp (inverse hL), one_mulVec] }

end LorentzMotion

namespace ConeImage

variable {O : Set (Point 2)}

theorem homeomorph (h : ConeImage O) :
    ∃ g : Point 2 ≃ₜ Point 2, O = g '' DoubleCone.cone := by
  have step (f : Point 2 ≃ₜ Point 2) {P : Set (Point 2)}
      (hP : ∃ g : Point 2 ≃ₜ Point 2, P = g '' DoubleCone.cone) :
      ∃ g : Point 2 ≃ₜ Point 2, f '' P = g '' DoubleCone.cone := by
    obtain ⟨g, rfl⟩ := hP
    exact ⟨g.trans f, Set.image_image f g _⟩
  induction h with
  | cone => exact ⟨Homeomorph.refl _, (Set.image_id _).symm⟩
  | translate _ p ih => exact step (Homeomorph.addRight p) ih
  | dilate _ r hr ih =>
    let f : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
    exact step f.toHomeomorph ih
  | rotate _ a ih => exact step (SpatialRotation.physical a).toHomeomorph ih
  | boost _ a s ih => exact step (directionalBoost a s).toHomeomorph ih
  | lorentz _ _ hL ih => exact step (LorentzMotion.physical hL).toHomeomorph ih

theorem open_nonempty (h : ConeImage O) : IsOpen O ∧ O.Nonempty := by
  obtain ⟨g, rfl⟩ := h.homeomorph
  exact ⟨g.isOpenMap _ DoubleCone.isOpen_cone, ⟨_, 0, DoubleCone.zero_mem_cone, rfl⟩⟩

theorem isBounded (h : ConeImage O) : Bornology.IsBounded O := by
  obtain ⟨g, rfl⟩ := h.homeomorph
  refine ((isCompact_closedBall (0 : Point 2) 1).image g.continuous).isBounded.subset
    (Set.image_mono ?_)
  intro x hx
  change |x 0| + Real.sqrt (x 1 ^ 2 + x 2 ^ 2) < 1 at hx
  have hs := (le_add_of_nonneg_left (abs_nonneg (x 0))).trans hx.le
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hx.le
  · refine (Real.le_sqrt_of_sq_le ?_).trans hs
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine (Real.le_sqrt_of_sq_le ?_).trans hs
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem compact_closure (h : ConeImage O) : IsCompact (closure O) :=
  h.isBounded.isCompact_closure

end ConeImage

end StressTensor.IsingIII.StarCore
end
