module

public import UniqueCFT.Conformal.Radial.FactorMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Moving the reflection in a pair of compressed insertions to
one side separates the supports. This gives two ordinary small-ball
representatives, one of them at the inverted center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ)
    {x y : Point 2} {u v : Space μ}

include hμ h in
theorem pull_project (z : Ambient μ) :
    (sphere μ).starProjection (pull hp z) = (sphere μ).starProjection z := by
  apply congrArg (sphere μ).subtypeL
  apply ext_inner_right ℝ
  intro w
  change ⟪(sphere μ).orthogonalProjectionOnto (pull hp z),w⟫ =
    ⟪(sphere μ).orthogonalProjectionOnto z,w⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (congrArg (fun y => ⟪pull hp z,y⟫) (pull_fixed hμ hp h w).symm).trans
    ((pull hp).inner_map_map z w.val)

include hμ hcf h in
theorem project_pair {a b : Ambient μ} (ha : a ∈ localSpace μ (inside 1))
    (hb : b ∈ localSpace μ (inside 1)) :
    ⟪(sphere μ).orthogonalProjectionOnto a,(sphere μ).orthogonalProjectionOnto b⟫ =
      ⟪a,pull hp b⟫ := by
  rw [separation hμ hcf _ ha _ (pull_outward hμ hp h hb),pull_project hμ hp h]
  rfl

include hμ in
theorem project_invert (hv : Primary hμ hcf.1 d v)
    (hy : y ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hx : r + radius x ≤ 1) (hb : s + radius y ≤ 1) (hc : s ≤ radius y / 2)
    (ha : r + 2*((sqLength y)⁻¹*s) ≤ radius (Kelvin.inv y-x)) (u : Space μ) :
    ⟪transmit hμ hcf.1 x r u,transmit hμ hcf.1 y s v⟫ =
      ⟪place hμ hcf.1 x r u.val,
        place hμ hcf.1 (Kelvin.inv y) ((sqLength y)⁻¹*s) (reflect hμ y v).val⟫ := by
  obtain ⟨φ,he,hp,h⟩ := Kelvin.sample hμ hcf
  have hm : Kelvin.Reads μ Δ φ := h
  have hi := place_inside hμ hcf.1 x hr (below_inside μ u.property)
  have hj := place_inside hμ hcf.1 y hs (below_inside μ v.property)
  have hi' := localSpace_mono μ ((insideAt_contained x r).trans
    (show inside (r + radius x) ⊆ inside 1 from fun _ h => lt_of_lt_of_le h hx)) hi
  have hj' := localSpace_mono μ ((insideAt_contained y s).trans
    (show inside (s + radius y) ⊆ inside 1 from fun _ h => lt_of_lt_of_le h hb)) hj
  have hout : insideAt x r ⊆ outsideAt (Kelvin.inv y) (2*((sqLength y)⁻¹*s)) := by
    intro z hz
    have hh := radius_triangle (Kelvin.inv y) z x
    rw [radius_sub (Kelvin.inv y) z] at hh
    change radius (z-x) < r at hz
    change _ < radius (z-Kelvin.inv y)
    linarith only [hh,hz,ha]
  rw [transmit_apply,transmit_apply,project_pair hμ hcf hp hm hi' hj',real_inner_comm,
    Primary.invert_at hμ hcf hp hm he hv hy hs hc (localSpace_mono μ hout hi),real_inner_comm]

end UniqueCFT.Radial
end
