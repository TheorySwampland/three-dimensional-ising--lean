module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import UniqueCFT.Conformal.Radial.Descendant
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import StressTensor.Shear.Matrix.Single
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Moving a radial insertion against an exterior test. Projecting first
onto a fixed enclosing sphere reduces differentiation to the translated
state on the unit sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r b : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u : Space μ} {F : Ambient μ} {x v : Point 2}

theorem insert_project (hu : Mode hcf.1 d u) (hb : 0 < b) (hr : 0 < r)
    (hv : r + radius v ≤ 1) (x : Point 2) :
    (sphereAt μ x b).starProjection (insertAt hμ hcf.1 d u (x + b • v) (b*r)) =
      insertAt hμ hcf.1 d (fieldAt hμ hcf.1 d u v) x b := by
  rw [insertAt, insertAt, map_smul, ← place_comp hμ hcf.1 hb hr,
    place_projection hμ hcf.1 x hb, fieldAt_eq hμ hcf hu hr hv,
    Submodule.coe_smul_of_tower, map_smul, Real.mul_rpow hb.le hr.le, mul_inv, smul_smul]
  rfl

theorem insert_offset (hu : Mode hcf.1 d u) (hb : 0 < b) (hr : 0 < r)
    (hv : r + radius v ≤ b) (hF : F ∈ localSpace μ (outsideAt x b)) :
    ⟪insertAt hμ hcf.1 d u (x+v) r, F⟫ =
      ⟪insertAt hμ hcf.1 d (fieldAt hμ hcf.1 d u (b⁻¹ • v)) x b, F⟫ := by
  have hi : insertAt hμ hcf.1 d u (x+v) r ∈ localSpace μ (insideAt x b) :=
    localSpace_mono μ (insideAt_subset (by rwa [add_sub_cancel_left]))
      (insert_inside hμ hcf.1 d u (x+v) hr)
  have hz : b⁻¹*r + radius (b⁻¹ • v) ≤ 1 := by
    rw [radius_scale (inv_pos.mpr hb), ← mul_add, inv_mul_le_iff₀ hb, mul_one]
    exact hv
  have he := insert_project hμ hcf hu hb (mul_pos (inv_pos.mpr hb) hr) hz x
  rw [smul_inv_smul₀ hb.ne', mul_inv_cancel_left₀ hb.ne'] at he
  rw [Shear.Element.project_pair hμ hcf hb hi hF, he]

/-- A directional derivative raises the radial degree by one. The test
need only be exterior to a slightly larger ball at the base point. -/
theorem insert_line_deriv (hu : Mode hcf.1 d u) (hr : 0 < r) (hb : r < b)
    (hF : F ∈ localSpace μ (outsideAt x b)) (v : Point 2) :
    HasLineDerivAt ℝ (fun z => ⟪insertAt hμ hcf.1 d u z r, F⟫)
      ⟪insertAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d v u) x r, F⟫ x v := by
  have hb' := hr.trans hb
  have ht : HasDerivAt (fun t : ℝ => t*b⁻¹) b⁻¹ 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const b⁻¹
  have hd := (fieldAt_line_deriv hμ hcf hu v).scomp_of_eq 0 ht (zero_mul b⁻¹).symm
  have he := (Shear.Element.read hμ hcf.1 x b F).hasFDerivAt.comp_hasDerivAt 0
    (hd.const_smul ((b^d)⁻¹))
  rw [smul_smul, ← mul_inv, ← Real.rpow_add_one hb'.ne', Shear.Element.read_apply,
    Submodule.coe_smul_of_tower, map_smul] at he
  rw [HasLineDerivAt, insert_pair hμ hcf (descendant_mode hμ hcf hu v) hr hb.le hF]
  refine he.congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => r + radius (t • v)) := by unfold radius; fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, r + radius (t • v) < b :=
    (hc.tendsto 0).eventually_lt_const (by simpa [radius_is_norm] using hb)
  filter_upwards [hnear] with t h
  rw [insert_offset hμ hcf hu hb' hr h.le hF, Function.comp_apply, Pi.smul_apply,
    Function.comp_apply, Shear.Element.read_apply, Submodule.coe_smul_of_tower,
    map_smul, smul_smul, mul_comm b⁻¹ t]
  rfl

end StressTensor.IsingIII.RadialSpin.Odd
end
