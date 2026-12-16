module

public import UniqueCFT.Conformal.Radial.Ball
public import UniqueCFT.Conformal.Radial.Affine
public import UniqueCFT.Conformal.Radial.Markov

/-! Similarities carry both sides of the sphere to the corresponding
translated balls. The transported orthogonal projections identify the
conditional means and prove separation for any center and radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation Entropy.Kosaki Set Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {c : Point 2} {x : Ambient μ} {U : Set (Point 2)}

theorem place_local (c : Point 2) (hr : 0 < r) (hx : x ∈ localSpace μ U) :
    place hμ hs c r x ∈ localSpace μ ((fun y => r • y + c) '' U) := by
  have h := move_local hs (-log r) hx
  rw [neg_neg,Real.exp_log hr] at h
  rw [place_apply,show (fun y => r • y + c) '' U =
    (fun y => y+c) '' ((fun y => r • y) '' U) by rw [image_image]]
  exact shiftLp_local hμ c h

theorem unplace_local (c : Point 2) (hr : 0 < r) (hx : x ∈ localSpace μ U) :
    unplace hμ hs c r x ∈ localSpace μ ((fun y => r⁻¹ • (y-c)) '' U) := by
  have h := move_local hs (log r) (shiftLp_local hμ (-c) hx)
  rw [Real.exp_neg,Real.exp_log hr,image_image] at h
  exact h

theorem place_inside (c : Point 2) (hr : 0 < r) (hx : x ∈ localSpace μ (inside 1)) :
    place hμ hs c r x ∈ localSpace μ (insideAt c r) := by
  refine localSpace_mono μ ?_ (place_local hμ hs c hr hx)
  rintro _ ⟨z,hz,rfl⟩
  change radius (r • z+c-c) < r
  rw [add_sub_cancel_right,radius_scale hr]
  exact mul_lt_of_lt_one_right hr hz

theorem place_outside (c : Point 2) (hr : 0 < r) (hx : x ∈ localSpace μ (outside 1)) :
    place hμ hs c r x ∈ localSpace μ (outsideAt c r) := by
  refine localSpace_mono μ ?_ (place_local hμ hs c hr hx)
  rintro _ ⟨z,hz,rfl⟩
  change r < radius (r • z+c-c)
  rw [add_sub_cancel_right,radius_scale hr]
  exact lt_mul_of_one_lt_right hr hz

theorem unplace_inside (hr : 0 < r) (hx : x ∈ localSpace μ (insideAt c r)) :
    unplace hμ hs c r x ∈ localSpace μ (inside 1) := by
  refine localSpace_mono μ ?_ (unplace_local hμ hs c hr hx)
  rintro _ ⟨z,hz,rfl⟩
  change radius (r⁻¹ • (z-c)) < 1
  rwa [radius_scale (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]

theorem unplace_outside (hr : 0 < r) (hx : x ∈ localSpace μ (outsideAt c r)) :
    unplace hμ hs c r x ∈ localSpace μ (outside 1) := by
  refine localSpace_mono μ ?_ (unplace_local hμ hs c hr hx)
  rintro _ ⟨z,hz,rfl⟩
  change 1 < radius (r⁻¹ • (z-c))
  rwa [radius_scale (inv_pos.mpr hr),lt_inv_mul_iff₀ hr,mul_one]

theorem place_sphere (c : Point 2) (hr : 0 < r) (hx : x ∈ sphere μ) :
    place hμ hs c r x ∈ sphereAt μ c r :=
  ⟨place_inside hμ hs c hr hx.1,place_outside hμ hs c hr hx.2⟩

theorem unplace_sphere (hr : 0 < r) (hx : x ∈ sphereAt μ c r) :
    unplace hμ hs c r x ∈ sphere μ :=
  ⟨unplace_inside hμ hs hr hx.1,unplace_outside hμ hs hr hx.2⟩

theorem place_projection (c : Point 2) (hr : 0 < r) (x : Ambient μ) :
    (sphereAt μ c r).starProjection (place hμ hs c r x) =
      place hμ hs c r ((sphere μ).starProjection x) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (place_sphere hμ hs c hr ((sphere μ).starProjection_apply_mem _)) ?_
  intro y hy
  have he := starProjection_inner_eq_zero x _ (unplace_sphere hμ hs hr hy)
  rw [← (place hμ hs c r).inner_map_map,map_sub,place_unplace] at he
  exact he

theorem unplace_projection (c : Point 2) (hr : 0 < r) (x : Ambient μ) :
    (sphere μ).starProjection (unplace hμ hs c r x) =
      unplace hμ hs c r ((sphereAt μ c r).starProjection x) := by
  apply (place hμ hs c r).injective
  rw [← place_projection hμ hs c hr,place_unplace,place_unplace]

include hμ in
theorem separation_at (hcf : IsConformalField μ Δ) (c : Point 2) (hr : 0 < r) :
    GermSeparation (sphereAt μ c r) (localSpace μ (insideAt c r))
      (localSpace μ (outsideAt c r)) := by
  intro x hx y hy
  have h := separation hμ hcf _ (unplace_inside hμ hcf.1 hr hx)
    _ (unplace_outside hμ hcf.1 hr hy)
  rwa [unplace_projection hμ hcf.1 c hr,unplace_projection hμ hcf.1 c hr,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map] at h

end UniqueCFT.Radial
end
