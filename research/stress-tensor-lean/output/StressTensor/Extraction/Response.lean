module

public import StressTensor.Extraction.Window

/-! The third spectral component of a single window defines the
point response, including the dilation law for every exterior test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Extraction

open QFTInfra.Foundation UniqueCFT.Radial Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Native (Response Outer ExteriorForm)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ)

include hμ in
theorem compressed_pair (ht : 0 ≤ t) {F : Ambient μ} (hF : F ∈ localSpace μ (inside 1))
    (G : Outer μ) :
    ⟪move hcf.1 t F, G.val⟫ =
      ⟪(S hcf.1 t ((sphere μ).orthogonalProjectionOnto F)).val, G.val⟫ := by
  rw [S_project hμ hcf ht hF, separation hμ hcf _ (inward hcf.1 ht hF) G.val G.property,
    ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr
      ((sphere μ).starProjection_apply_mem _)]
  rfl

namespace Window

variable (U : Window hμ)

def exterior : ExteriorForm μ where
  eval := {
    toFun := fun A => (innerSL ℝ (U.read A).val).comp
      (KernelScale.space μ (outside 1)).subtypeL
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro G
      change ⟪(U.read (A+B)).val,G.val⟫ = ⟪(U.read A).val,G.val⟫ + ⟪(U.read B).val,G.val⟫
      rw [map_add, coe_add, inner_add_left]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro G
      change ⟪(U.read (c • A)).val,G.val⟫ = c * ⟪(U.read A).val,G.val⟫
      rw [map_smul, coe_smul_of_tower, real_inner_smul_left] }
  localize A _ h := h _ (below_inside μ (U.read A).property)

theorem exterior_eval (A : Tensor) (G : Outer μ) :
    U.exterior.eval A G = ⟪(U.read A).val,G.val⟫ := rfl

theorem exterior_W : U.exterior.W = U.read := by
  apply LinearMap.ext
  intro A
  apply ext_inner_right ℝ
  intro v
  exact U.exterior.W_sphere A v

def make (hs : IsScaleCovariant μ Δ)
    (hm : ∀ A, Mode hs 3 (U.read A)) (hc : IsConformalField μ Δ) : Response hμ hs where
  toExteriorForm := U.exterior
  spinFlip := by
    intro A G
    change ⟪(U.read A).val, spinLp hμ G.val⟫ = ⟪(U.read A).val,G.val⟫
    rw [← (spinLp hμ).inner_map_map (U.read A).val G.val, ← spin_val, U.even]
  mirror := by
    intro y A G
    change ⟪(U.read (transform (householder y) A)).val,G.val⟫ =
      ⟪(U.read A).val, reflectLp hμ y G.val⟫
    rw [U.mirror, reflect_val, ← (reflectLp hμ y).inner_map_map
      (reflectLp hμ y (U.read A).val) G.val, reflectLp_twice]
  symmetric := by
    intro A G
    rw [U.exterior_eval, U.symmetric, U.exterior_eval]
  dilate := by
    intro A t ht G
    change ⟪(U.read A).val, move hs (-t) G.val⟫ = Real.exp (-t*3) * ⟪(U.read A).val,G.val⟫
    have hp : (sphere μ).orthogonalProjectionOnto (U.read A).val = U.read A :=
      Subtype.ext (starProjection_eq_self_iff.mpr (U.read A).property)
    rw [← move_inner, compressed_pair (hμ := hμ) hc ht (below_inside μ (U.read A).property) G,
      hp, hm A t ht, coe_smul_of_tower,
      real_inner_smul_left]

def response : Response hμ hcf.1 :=
  (U.level hcf 3).make hcf.1 (U.mode hcf 3) hcf

@[simp] theorem response_W (A : Tensor) :
    (U.response hcf).W A = component hcf.1 3 (U.read A) :=
  LinearMap.congr_fun (U.level hcf 3).exterior_W A

end Window
end StressTensor.Extraction
end
