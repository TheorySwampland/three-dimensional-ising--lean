module

public import StressTensor.Shear.Sector
public import UniqueCFT.Conformal.Radial.Coordinate
public import UniqueCFT.Conformal.Radial.MirrorPrimary

/-! Symmetry of the complete sphere record and of every spectral projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

/-- This character is imposed on the observable itself, before projecting
to any sphere. No support condition is part of the character. -/
structure LocalSector (x : Ambient μ) : Prop where
  even : spinLp hμ x = x
  first : reflectLp hμ (axis 0) x = -x
  second : reflectLp hμ (axis 1) x = -x
  third : reflectLp hμ (axis 2) x = x
  swap : reflectLp hμ (axis 1 - axis 0) x = x

theorem shell_spin (r : ℝ) (x : Ambient μ) :
    spin hμ (shell hs r x) = shell hs r (spinLp hμ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map _ y,spin_twice,
    shell_apply,shell_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    spin_val,← spinLp_move,← (spinLp hμ).inner_map_map _ (spinLp hμ y.val),spinLp_twice]

theorem shell_reflect (r : ℝ) (u : Point 2) (x : Ambient μ) :
    reflect hμ u (shell hs r x) = shell hs r (reflectLp hμ u x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (reflect hμ u).inner_map_map _ y,reflect_twice,
    shell_apply,shell_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    reflect_val,← reflectLp_move,← (reflectLp hμ u).inner_map_map _ (reflectLp hμ u y.val),
    reflectLp_twice]

variable {hμ} in
theorem LocalSector.on_shell {x : Ambient μ} (h : LocalSector hμ x) (r : ℝ) :
    Sector hμ (shell hs r x) := by
  constructor
  · rw [UniqueCFT.Radial.Even,shell_spin,h.even]
  · rw [shell_reflect,h.first,map_neg]
  · rw [shell_reflect,h.second,map_neg]
  · rw [shell_reflect,h.third]
  · rw [shell_reflect,h.swap]

include hμ in
theorem component_comm (T : Space μ →ₗᵢ[ℝ] Space μ)
    (hT : ∀ e x, Mode hcf.1 e x → Mode hcf.1 e (T x)) (d : ℝ) (x : Space μ) :
    T (component hcf.1 d x) = component hcf.1 d (T x) := by
  let L := T.toContinuousLinearMap
  have he : L.comp (component hcf.1 d) = (component hcf.1 d).comp L := by
    apply mode_ext hμ hcf
    intro e y hy
    change T (component hcf.1 d y) = component hcf.1 d (T y)
    by_cases h : d = e
    · subst e
      rw [component_self _ hy,component_self _ (hT _ _ hy)]
    rw [component_other hμ hcf hy h,component_other hμ hcf (hT _ _ hy) h,map_zero]
  exact DFunLike.congr_fun he x

theorem component_reflect (u : Point 2) (d : ℝ) (x : Space μ) :
    reflect hμ u (component hcf.1 d x) = component hcf.1 d (reflect hμ u x) :=
  component_comm hμ hcf (reflect hμ u) (fun _ _ hw => hw.reflect_mode hμ u) d x

theorem component_spin (d : ℝ) (x : Space μ) :
    spin hμ (component hcf.1 d x) = component hcf.1 d (spin hμ x) :=
  component_comm hμ hcf (spin hμ) (fun _ _ hw => hw.spin_mode hμ) d x

variable {hμ} {x y : Space μ}

theorem Sector.at_level (h : Sector hμ x) (d : ℝ) : Sector hμ (component hcf.1 d x) := by
  constructor
  · rw [UniqueCFT.Radial.Even,component_spin hμ hcf,show spin hμ x = x from h.even]
  · rw [component_reflect hμ hcf,h.first,map_neg]
  · rw [component_reflect hμ hcf,h.second,map_neg]
  · rw [component_reflect hμ hcf,h.third]
  · rw [component_reflect hμ hcf,h.swap]

theorem Sector.sub (hx : Sector hμ x) (hy : Sector hμ y) : Sector hμ (x-y) := by
  constructor
  · rw [UniqueCFT.Radial.Even,map_sub,show spin hμ x = x from hx.even,show spin hμ y = y from hy.even]
  · rw [map_sub,hx.first,hy.first,neg_sub_neg,neg_sub]
  · rw [map_sub,hx.second,hy.second,neg_sub_neg,neg_sub]
  · rw [map_sub,hx.third,hy.third]
  · rw [map_sub,hx.swap,hy.swap]

theorem Sector.smul (hx : Sector hμ x) (c : ℝ) : Sector hμ (c • x) := by
  constructor
  · rw [UniqueCFT.Radial.Even,map_smul,show spin hμ x = x from hx.even]
  · rw [map_smul,hx.first,smul_neg]
  · rw [map_smul,hx.second,smul_neg]
  · rw [map_smul,hx.third]
  · rw [map_smul,hx.swap]

theorem Sector.on_ambient (hx : Sector hμ x) : LocalSector hμ x.val :=
  ⟨congrArg Subtype.val hx.even, congrArg Subtype.val hx.first,
   congrArg Subtype.val hx.second, congrArg Subtype.val hx.third, congrArg Subtype.val hx.swap⟩

end StressTensor.Shear
end
