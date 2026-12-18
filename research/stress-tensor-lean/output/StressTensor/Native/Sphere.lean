module

public import StressTensor.Native.Basic
public import UniqueCFT.Conformal.Radial.Semigroup
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Represent a raw exterior response by one and the same vector on
the unit sphere. The Riesz representation on the sphere suffices
because the unit ball separates its interior and exterior. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}
open Submodule

def sphereOuter (μ : FieldLaw) : Space μ →ₗᵢ[ℝ] Outer μ where
  toFun v := ⟨v.val, below_outside μ v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

namespace ExteriorForm

variable (E : ExteriorForm μ)

def W : Tensor →ₗ[ℝ] Space μ where
  toFun A := (InnerProductSpace.toDual ℝ (Space μ)).symm
    ((E.eval A).comp (sphereOuter μ).toContinuousLinearMap)
  map_add' A B := by
    apply ext_inner_right ℝ
    intro v
    simp only [inner_add_left, InnerProductSpace.toDual_symm_apply, map_add,
      ContinuousLinearMap.comp_apply, add_apply]
  map_smul' c A := by
    apply ext_inner_right ℝ
    intro v
    simp only [RingHom.id_apply, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      map_smul, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]

theorem W_sphere (A : Tensor) (v : Space μ) :
    ⟪E.W A,v⟫ = E.eval A (sphereOuter μ v) :=
  InnerProductSpace.toDual_symm_apply

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
include hμ hcf

theorem eval_project (A : Tensor) (G : Outer μ) :
    E.eval A G = E.eval A (sphereOuter μ ((sphere μ).orthogonalProjectionOnto G.val)) := by
  rw [← sub_eq_zero, ← map_sub]
  apply E.localize
  intro F hF
  change ⟪F, G.val - (sphere μ).starProjection G.val⟫ = 0
  rw [inner_sub_right, separation hμ hcf F hF G.val G.property,
    inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr
      ((sphere μ).starProjection_apply_mem _), sub_self]

/-- Every exterior test has its original point response against the same
sphere vector. No eigenmode or assumed stress spectrum is used. -/
theorem W_outer (A : Tensor) (G : Outer μ) :
    ⟪(E.W A).val,G.val⟫ = E.eval A G := by
  rw [E.eval_project hμ hcf, ← E.W_sphere, inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem W_zero_iff (A : Tensor) : E.W A = 0 ↔ ∀ G, E.eval A G = 0 := by
  constructor
  · intro h G
    rw [← E.W_outer hμ hcf, h, Submodule.coe_zero, inner_zero_left]
  intro h
  apply ext_inner_right ℝ
  intro v
  rw [E.W_sphere, h, inner_zero_left]

end ExteriorForm

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    (P : Response hμ hs)

theorem W_even (A : Tensor) : UniqueCFT.Radial.Even hμ (P.W A) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map _ y, spin_twice,
    P.toExteriorForm.W_sphere, P.toExteriorForm.W_sphere]
  exact P.spinFlip A (sphereOuter μ y)

theorem W_mirror (y : Point 2) (A : Tensor) :
    P.W (transform (householder y) A) = reflect hμ y (P.W A) := by
  apply ext_inner_right ℝ
  intro v
  rw [← (reflect hμ y).inner_map_map (reflect hμ y (P.W A)) v, reflect_twice,
    P.toExteriorForm.W_sphere, P.toExteriorForm.W_sphere]
  exact P.mirror y A (sphereOuter μ v)

theorem W_symmetric (A : Tensor) : P.W A.transpose = P.W A := by
  apply ext_inner_right ℝ
  intro v
  rw [P.toExteriorForm.W_sphere, P.toExteriorForm.W_sphere, P.symmetric]

variable (hcf : IsConformalField μ Δ) (Q : Response hμ hcf.1)

/-- Positive radial time acts on the representative through the exact
dimension-three character of the exterior functional. -/
theorem W_mode (A : Tensor) : Mode hcf.1 3 (Q.W A) := by
  intro t ht
  apply ext_inner_right ℝ
  intro v
  rw [S_inner, move_inner, real_inner_smul_left (Q.W A) v, Q.toExteriorForm.W_sphere]
  exact (Q.toExteriorForm.W_outer hμ hcf A (outerMove hcf.1 ht (sphereOuter μ v))).trans
    (Q.dilate A t ht (sphereOuter μ v))

end Response
end StressTensor.Native
end
