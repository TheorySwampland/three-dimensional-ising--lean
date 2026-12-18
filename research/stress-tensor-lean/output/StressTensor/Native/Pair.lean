module

public import StressTensor.Native.Local
public import UniqueCFT.Conformal.Radial.PrimaryTwo
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact pairing of two disjoint cubic projections. Both round inputs
can be reduced to the smaller radius before removing the projections.
The two-point coefficient therefore uses the original sphere inner product. -/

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
open Submodule KernelScale Metric Shear
open UniqueCFT (norm_le_euclidean_radius radius_sq)

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {r s t : ℝ} {u v : Space μ} {x y : Point 2}

theorem cube_at_radius (hu : Mode hcf.1 3 u) (ht : 0 < t) (hr : t ≤ r) :
    shiftLp hμ x (cube r (profile hcf.1 u r)) =
      (space μ {z | r < dist z x}).starProjection (shiftLp hμ x (profile hcf.1 u t)) := by
  rw [projection_exterior hμ, shiftLp_add, neg_add_cancel, shiftLp_zero,
    ← predict_profile hμ hcf hu ht hr, cube_predict]
  rfl

theorem ball_far (hd : r + s ≤ dist y x) :
    space μ (ball x r) ≤ space μ {z | s < dist z y} := by
  apply localSpace_mono
  intro z hz
  have h := mem_ball.mp hz
  change s < dist z y
  rw [dist_comm]
  linarith only [h, hd, dist_triangle y z x]

theorem cube_pair_at_radius (hu : Mode hcf.1 3 u) (hv : Mode hcf.1 3 v)
    (ht : 0 < t) (hr : t ≤ r) (hs : t ≤ s) (hd : r + s ≤ dist y x) :
    ⟪shiftLp hμ x (cube r (profile hcf.1 u r)),shiftLp hμ y (cube s (profile hcf.1 v s))⟫ =
      ⟪shiftLp hμ x (profile hcf.1 u t),shiftLp hμ y (profile hcf.1 v t)⟫ := by
  have hg := ball_far (show s + r ≤ dist x y by rw [add_comm, dist_comm]; exact hd)
    (cube_local hμ hcf hv (ht.trans_le hs))
  have hf := ball_far (show t + s ≤ dist y x from
    (add_le_add_left hr s).trans hd) (profile_mem hμ hcf.1 u ht)
  rw [cube_at_radius hμ hcf hu ht hr, inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hg, cube_at_radius hμ hcf hv ht hs,
    ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hf]

theorem profile_primary_pair (hu : UniqueCFT.Radial.Primary hμ hcf.1 3 u)
    (hv : UniqueCFT.Radial.Primary hμ hcf.1 3 v)
    (ht : 0 < t) (hd : t ≤ radius (y-x)/2) :
    ⟪shiftLp hμ x (profile hcf.1 u t),shiftLp hμ y (profile hcf.1 v t)⟫ =
      ⟪u,reflect hμ (y-x) v⟫ / radius (y-x)^6 := by
  have h := primary_two hμ hcf hu hv ht ht hd hd
  rw [place_apply, place_apply, ← radius_sq, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at h
  have hh : 0 < radius (y-x) := by linarith only [ht,hd]
  rw [profile, profile, map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right, h]
  field_simp

theorem cube_primary_pair (hu : UniqueCFT.Radial.Primary hμ hcf.1 3 u)
    (hv : UniqueCFT.Radial.Primary hμ hcf.1 3 v)
    (hr : 0 < r) (hs : 0 < s) (hd : r + s ≤ dist y x) :
    ⟪shiftLp hμ x (cube r (profile hcf.1 u r)),shiftLp hμ y (cube s (profile hcf.1 v s))⟫ =
      ⟪u,reflect hμ (y-x) v⟫ / radius (y-x)^6 := by
  have ht := lt_min hr hs
  rw [cube_pair_at_radius hμ hcf hu.mode hv.mode ht (min_le_left _ _) (min_le_right _ _) hd]
  apply profile_primary_pair hμ hcf hu hv ht
  rw [dist_eq_norm] at hd
  linarith only [norm_le_euclidean_radius (y-x), hd, min_le_left r s, min_le_right r s]

end StressTensor.Native
end
