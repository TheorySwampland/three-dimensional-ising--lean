module

public import UniqueCFT.Conformal.Radial.Transfer
public import UniqueCFT.Conformal.Radial.Mode
import Mathlib.Tactic.Linarith

/-! The compressed similarity of a round ball contained in the unit
ball. Markov separation gives exact composition for nested balls. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {c z : Point 2} {x : Ambient μ}

def transmit (c : Point 2) (r : ℝ) : Space μ →L[ℝ] Space μ :=
  ((sphere μ).orthogonalProjectionOnto.comp (place hμ hs c r).toContinuousLinearMap).comp
    (sphere μ).subtypeL

theorem transmit_apply (c : Point 2) (r : ℝ) (w : Space μ) :
    transmit hμ hs c r w =
      (sphere μ).orthogonalProjectionOnto (place hμ hs c r w.val) := rfl

theorem transmit_concentric (r : ℝ) (w : Space μ) :
    transmit hμ hs 0 r w = S hs (-log r) w := by
  rw [transmit_apply,place_apply,shiftLp_zero,S_apply]

theorem transmit_unit (w : Space μ) : transmit hμ hs 0 1 w = w := by
  rw [transmit_concentric,Real.log_one,neg_zero,S_zero,one_apply_eq_self]

theorem transmit_bound (c : Point 2) (r : ℝ) (w : Space μ) :
    ‖transmit hμ hs c r w‖ ≤ ‖w‖ :=
  ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq
    ((place hμ hs c r).norm_map w.val)

theorem transmit_continuous (r : ℝ) (w : Space μ) :
    Continuous (fun c => transmit hμ hs c r w) :=
  (sphere μ).orthogonalProjectionOnto.continuous.comp (place_continuous hμ hs r w.val)

theorem transmit_inner (c : Point 2) (r : ℝ) (w v : Space μ) :
    ⟪transmit hμ hs c r w,v⟫ = ⟪place hμ hs c r w.val,v.val⟫ := by
  rw [transmit_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

include hμ hcf in
theorem project_below (hr : 0 < r) (hc : r + radius c ≤ 1)
    (hx : x ∈ localSpace μ (insideAt c r)) :
    (sphere μ).orthogonalProjectionOnto x =
      (sphere μ).orthogonalProjectionOnto ((sphereAt μ c r).starProjection x) := by
  apply ext_inner_right ℝ
  intro v
  have hv : v.val ∈ localSpace μ (outsideAt c r) := by
    have hh : outside 1 ⊆ outsideAt c r := by
      simpa using (outsideAt_subset (c := c) (d := 0) (s := 1) (r := r) (by simpa using hc))
    exact localSpace_mono μ hh (below_outside μ v.property)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,separation_at hμ hcf c hr _ hx _ hv]
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr ((sphereAt μ c r).starProjection_apply_mem x)]

theorem transmit_project (hr : 0 < r) (hc : r + radius c ≤ 1)
    (hx : x ∈ localSpace μ (inside 1)) :
    transmit hμ hcf.1 c r ((sphere μ).orthogonalProjectionOnto x) =
      (sphere μ).orthogonalProjectionOnto (place hμ hcf.1 c r x) := by
  rw [project_below hμ hcf hr hc (place_inside hμ hcf.1 c hr hx),
    place_projection hμ hcf.1 c hr]
  rfl

theorem transmit_comp (hr : 0 < r) (hc : r + radius c ≤ 1)
    (hs : 0 < s) (hz : s + radius z ≤ 1) (w : Space μ) :
    transmit hμ hcf.1 c r (transmit hμ hcf.1 z s w) =
      transmit hμ hcf.1 (c + r • z) (r*s) w := by
  have hi : insideAt z s ⊆ inside 1 :=
    (insideAt_contained z s).trans fun _ hx => lt_of_lt_of_le hx hz
  rw [transmit_apply hμ hcf.1 z,transmit_project hμ hcf hr hc
    (localSpace_mono μ hi (place_inside hμ hcf.1 z hs (below_inside μ w.property))),
    place_comp hμ hcf.1 hr hs,transmit_apply]

theorem transmit_shrink (hr : 0 < r) (hc : r + radius c ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1) {w : Space μ} (hw : Mode hcf.1 d w) :
    transmit hμ hcf.1 c (r*s) w = s^d • transmit hμ hcf.1 c r w := by
  have h := transmit_comp hμ hcf hr hc hs
    (z := 0) (by simpa [radius_is_norm] using hs') w
  rw [smul_zero,add_zero,transmit_concentric,hw _ (neg_nonneg.mpr (Real.log_nonpos hs.le hs')),
    neg_neg,← Real.rpow_def_of_pos hs,map_smul] at h
  exact h.symm

end UniqueCFT.Radial
end
