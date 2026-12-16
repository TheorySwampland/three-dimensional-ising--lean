module

public import UniqueCFT.Conformal.Radial.Reverse
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Dilation compressed to the common sphere record. Markov separation
allows a projection at each intermediate sphere. Reflection identifies
the compressed inward and outward motions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Entropy.Kosaki
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s t : ℝ} (hs : IsScaleCovariant μ Δ)

/-- Radial evolution with the logarithm of the contraction as time. -/
def S (t : ℝ) : Space μ →L[ℝ] Space μ :=
  (sphere μ).orthogonalProjectionOnto.comp
    ((move hs t).toContinuousLinearMap.comp (sphere μ).subtypeL)

theorem S_apply (t : ℝ) (x : Space μ) :
    S hs t x = (sphere μ).orthogonalProjectionOnto (move hs t x.val) := rfl

theorem S_inner (t : ℝ) (x y : Space μ) :
    ⟪S hs t x,y⟫ = ⟪move hs t x.val,y.val⟫ := by
  rw [S_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem inner_S (t : ℝ) (x y : Space μ) :
    ⟪x,S hs t y⟫ = ⟪x.val,move hs t y.val⟫ := by
  rw [S_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

@[simp] theorem S_zero : S hs 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [S_apply,move_zero]
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)

theorem S_contract (t : ℝ) : ‖S hs t‖ ≤ 1 := by
  apply (S hs t).opNorm_le_bound zero_le_one
  intro x
  rw [S_apply,one_mul]
  exact ((sphere μ).norm_orthogonalProjectionOnto_apply_le _).trans_eq
    ((move hs t).norm_map x.val)

theorem S_continuous (x : Space μ) : Continuous (fun t => S hs t x) :=
  (sphere μ).orthogonalProjectionOnto.continuous.comp (move_continuous hs x.val)

theorem S_adjoint (t : ℝ) : (S hs t).adjoint = S hs (-t) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,S_inner,inner_S,move_inner]

theorem S_selfAdjoint_of_fixed (hμ : IsSubsequentialScalingLimit ν p a μ)
    {φ : TemperedField → TemperedField} (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ)
    (hf : ∀ x ∈ sphere μ, Lp.compMeasurePreserving φ hp x = x) (t : ℝ) :
    IsSelfAdjoint (S hs t) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪S hs t x,y⟫ = ⟪x,S hs t y⟫
  rw [S_inner,inner_S,move_inner]
  let J : Ambient μ →ₗᵢ[ℝ] Ambient μ := Lp.compMeasurePreservingₗᵢ ℝ φ hp
  have he : J (move hs t y.val) = move hs (-t) y.val := by
    rw [show J (move hs t y.val) = _ from move_reverse hμ hs hp h t y.val,hf _ y.property]
  have hx : J x.val = x.val := hf _ x.property
  rw [← J.inner_map_map x.val (move hs t y.val),hx,he]

theorem S_project_of_separation
    (h : GermSeparation (sphere μ) (localSpace μ (inside 1)) (localSpace μ (outside 1)))
    (ht : 0 ≤ t) {x : Ambient μ} (hx : x ∈ localSpace μ (inside 1)) :
    S hs t ((sphere μ).orthogonalProjectionOnto x) =
      (sphere μ).orthogonalProjectionOnto (move hs t x) := by
  apply ext_inner_right ℝ
  intro y
  rw [S_inner,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    move_inner,move_inner]
  have hh := h x hx _ (outward hs ht (below_outside μ y.property))
  rw [hh]
  change ⟪(sphere μ).starProjection x,move hs (-t) y.val⟫ = _
  conv_rhs =>
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((sphere μ).starProjection_apply_mem x)]

theorem S_add_of_separation
    (h : GermSeparation (sphere μ) (localSpace μ (inside 1)) (localSpace μ (outside 1)))
    (hu : 0 ≤ s) (ht : 0 ≤ t) : S hs (s+t) = S hs s * S hs t := by
  apply ContinuousLinearMap.ext
  intro x
  change S hs (s+t) x = S hs s (S hs t x)
  rw [S_apply,S_apply hs t,move_add,S_project_of_separation hs h hu
    (inward hs ht (below_inside μ x.property))]

end UniqueCFT.Radial
end
