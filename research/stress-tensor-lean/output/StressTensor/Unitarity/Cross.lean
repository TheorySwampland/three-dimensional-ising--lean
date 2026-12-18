module

public import StressTensor.Unitarity.Action
public import StressTensor.Unitarity.Contract
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two independent shear directions are permitted here. The Cartesian
multiplets that they generate pair by exactly the same scalar Gram
matrix as their initial shears. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem trace_zero (P : Tensor) (hp : P.trace = 0) :
    P 0 0 = -P 1 1 - P 2 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at hp
  linarith only [hp]

namespace Angular

def combination (A : Angular E) (u : E) (P : Tensor) : E :=
  (2 * P 0 1) • u + (2 * P 0 2) • A.Z u + (2 * P 1 2) • A.Y u +
    P 1 1 • A.X u + P 2 2 • A.Y (A.Z u)

theorem combination_eq (A : Angular E) (u : E) (P : Tensor) (hp : P.IsSymm) (ht : P.trace = 0) :
    (∑ i, ∑ j, P i j • A.tensor u i j) = A.combination u P := by
  rw [ShearOrbit.reduced]
  simp [combination, Fin.sum_univ_three, hp.apply 0 1, hp.apply 0 2,
    hp.apply 1 2, trace_zero P ht]
  module

end Angular

namespace ShearOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {u v : E}

private theorem square_pair (X : E →ₗ[ℝ] E) (h : ∀ x y, ⟪X x,y⟫ = -⟪x,X y⟫)
    (x y : E) : ⟪X (X x),y⟫ = ⟪x,X (X y)⟫ := by
  rw [h, h, neg_neg]

private theorem different_speeds (X : E →ₗ[ℝ] E)
    (h : ∀ x y, ⟪X x,y⟫ = -⟪x,X y⟫) {x y : E}
    (hx : X (X x) = -(4:ℝ) • x) (hy : X (X y) = -y) : ⟪x,y⟫ = 0 := by
  have he := square_pair X h x y
  rw [hx, hy, real_inner_smul_left, inner_neg_right] at he
  linarith

/-- The four other coordinates of the multiplet are orthogonal to all
initial shears, without any assumption that the shear space is simple. -/
theorem orthogonal (hu : ShearOrbit A u) (hv : ShearOrbit A v) :
    ⟪u,A.X v⟫ = 0 ∧ ⟪u,A.Y v⟫ = 0 ∧ ⟪u,A.Z v⟫ = 0 ∧ ⟪u,A.Y (A.Z v)⟫ = 0 := by
  have hE : ⟪u,A.Y (A.Z v)⟫ = 0 := by
    rw [real_inner_comm]
    exact different_speeds A.Y A.skewY (by rw [hv.yyz, map_smul]) hu.yy
  have hX : ⟪u,A.X v⟫ = 0 := by
    have he := square_pair A.Y A.skewY u (A.X v)
    rw [hu.yy, hv.yx, map_smul, inner_neg_left, real_inner_smul_right, hE] at he
    linarith
  exact ⟨hX, different_speeds A.X A.skewX hu.xx (by rw [hv.xy,map_neg,hv.xz]),
    different_speeds A.X A.skewX hu.xx (by rw [hv.xz,hv.xy]), hE⟩

theorem cross_sum (hu : ShearOrbit A u) (hv : ShearOrbit A v) (P Q : Tensor) :
    ⟪A.combination u P,A.combination v Q⟫ = 2 * ⟪u,v⟫ *
      (2 * (P 0 1 * Q 0 1 + P 0 2 * Q 0 2 + P 1 2 * Q 1 2) +
       2 * (P 1 1 * Q 1 1 + P 2 2 * Q 2 2) + P 1 1 * Q 2 2 + P 2 2 * Q 1 1) := by
  obtain ⟨ux,uy,uz,ue⟩ := hu.orthogonal hv
  have xu : ⟪A.X u,v⟫ = 0 := by rw [A.skewX, ux, neg_zero]
  have yu : ⟪A.Y u,v⟫ = 0 := by rw [A.skewY, uy, neg_zero]
  have zu : ⟪A.Z u,v⟫ = 0 := by rw [A.skewZ, uz, neg_zero]
  have eu : ⟪A.Y (A.Z u),v⟫ = 0 := (real_inner_comm _ _).trans (hv.orthogonal hu).2.2.2
  have xx : ⟪A.X u,A.X v⟫ = 4 * ⟪u,v⟫ := by
    rw [A.skewX, hv.xx, real_inner_smul_right]
    ring
  have yy : ⟪A.Y u,A.Y v⟫ = ⟪u,v⟫ := by rw [A.skewY, hv.yy, inner_neg_right, neg_neg]
  have zz : ⟪A.Z u,A.Z v⟫ = ⟪u,v⟫ := by rw [A.skewZ, hv.zz, inner_neg_right, neg_neg]
  have ee : ⟪A.Y (A.Z u),A.Y (A.Z v)⟫ = 4 * ⟪u,v⟫ := by
    rw [A.skewY, hv.yyz, real_inner_smul_right, zz]
    ring
  have xy : ⟪A.X u,A.Y v⟫ = 0 := by simp only [A.skewX, hv.xy, inner_neg_right, uz, neg_zero]
  have xz : ⟪A.X u,A.Z v⟫ = 0 := by rw [A.skewX, hv.xz, uy, neg_zero]
  have yx : ⟪A.Y u,A.X v⟫ = 0 := by rw [A.skewY, hv.yx, real_inner_smul_right, uz, mul_zero, neg_zero]
  have zx : ⟪A.Z u,A.X v⟫ = 0 := by rw [A.skewZ, hv.zx, real_inner_smul_right, uy, mul_zero, neg_zero]
  have yz : ⟪A.Y u,A.Z v⟫ = 0 := by rw [A.skewY, ue, neg_zero]
  have zy : ⟪A.Z u,A.Y v⟫ = 0 := by
    have he := congrArg (fun w => ⟪u,w⟫) (A.YZ v)
    simp only [inner_sub_right, ux, ue] at he
    rw [A.skewZ]
    linarith
  have xe : ⟪A.X u,A.Y (A.Z v)⟫ = 2 * ⟪u,v⟫ := by
    rw [A.skewX, hv.xyz, real_inner_smul_right]
    ring
  have ex : ⟪A.Y (A.Z u),A.X v⟫ = 2 * ⟪u,v⟫ := by
    rw [A.skewY, hv.yx, real_inner_smul_right, zz]
    ring
  have ye : ⟪A.Y u,A.Y (A.Z v)⟫ = 0 := by
    rw [A.skewY, hv.yyz, real_inner_smul_right, uz, mul_zero, neg_zero]
  have ey : ⟪A.Y (A.Z u),A.Y v⟫ = 0 := by rw [A.skewY, hv.yy, inner_neg_right, zu, neg_zero, neg_zero]
  have ze : ⟪A.Z u,A.Y (A.Z v)⟫ = 0 := by
    rw [A.skewZ, hv.zyz, real_inner_smul_right, uy, mul_zero, neg_zero]
  have ez : ⟪A.Y (A.Z u),A.Z v⟫ = 0 := by rw [A.skewY, ze, neg_zero]
  simp only [Angular.combination, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ux, uy, uz, ue, xu, yu, zu, eu, xx, yy, zz, ee,
    xy, xz, yx, zx, yz, zy, xe, ex, ye, ey, ze, ez]
  ring

theorem tensor_mixed_pair (hu : ShearOrbit A u) (hv : ShearOrbit A v) (P Q : Tensor)
    (hp : P.IsSymm) (ht : P.trace = 0) (hq : Q.IsSymm) (hu' : Q.trace = 0) :
    ⟪∑ i, ∑ j, P i j • A.tensor u i j,∑ i, ∑ j, Q i j • A.tensor v i j⟫ =
      2 * ⟪u,v⟫ * contract P Q := by
  rw [Angular.combination_eq A u P hp ht, Angular.combination_eq A v Q hq hu',
    cross_sum hu hv P Q]
  simp only [contract, Fin.sum_univ_three, hp.apply 0 1, hp.apply 0 2, hp.apply 1 2,
    hq.apply 0 1, hq.apply 0 2, hq.apply 1 2, trace_zero P ht, trace_zero Q hu']
  ring

end ShearOrbit

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ)

theorem contractTensor_mixed_pair (u v : prim hμ hcf.1 3)
    (hu : Shear.Sector hμ u.val) (hv : Shear.Sector hμ v.val)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0) :
    ⟪contractTensor hμ hcf u A,contractTensor hμ hcf v B⟫ = 2 * ⟪u,v⟫ * contract A B := by
  have he (w : prim hμ hcf.1 3) (P : Tensor) : contractTensor hμ hcf w P =
      (∑ i, ∑ j, P i j • (rotations hμ hcf 3).tensor w i j).val := by
    simp only [contractTensor_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, shearTensor]
  rw [he u A, he v B]
  exact ShearOrbit.tensor_mixed_pair (sector_orbit hμ hcf u hu le_rfl)
    (sector_orbit hμ hcf v hv le_rfl) A B hA hAT hB hBT

end StressTensor.Unitarity
end
