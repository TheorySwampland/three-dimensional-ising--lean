module

public import StressTensor.Unitarity.Cross

/-! Radial normalization from a single shear. The two diagonal
directions have angle π/3, are orthogonal to the three shears and
have twice their norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Angular

theorem combination_inner {A : Angular E} {u : E} (h : ShearOrbit A u) (P Q : Tensor) :
    ⟪A.combination u P,A.combination u Q⟫ = 2 * ‖u‖^2 *
      (2 * (P 0 1 * Q 0 1 + P 0 2 * Q 0 2 + P 1 2 * Q 1 2) +
       2 * (P 1 1 * Q 1 1 + P 2 2 * Q 2 2) + P 1 1 * Q 2 2 + P 2 2 * Q 1 1) := by
  simpa only [real_inner_self_eq_norm_sq] using h.cross_sum h P Q

theorem tensor_pair {A : Angular E} {u : E} (h : ShearOrbit A u) (P Q : Tensor)
    (hp : P.IsSymm) (ht : P.trace = 0) (hq : Q.IsSymm) (hu : Q.trace = 0) :
    ⟪∑ i, ∑ j, P i j • A.tensor u i j,∑ i, ∑ j, Q i j • A.tensor u i j⟫ =
      2 * ‖u‖^2 * contract P Q := by
  simpa only [real_inner_self_eq_norm_sq] using h.tensor_mixed_pair h P Q hp ht hq hu

end Angular

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ)

theorem contractTensor_pair (u : prim hμ hcf.1 3) (h : Shear.Sector hμ u.val)
    (A B : Tensor) (hA : A.IsSymm) (hAT : A.trace = 0) (hB : B.IsSymm) (hBT : B.trace = 0) :
    ⟪contractTensor hμ hcf u A,contractTensor hμ hcf u B⟫ = 2 * ‖u‖^2 * contract A B := by
  simpa only [real_inner_self_eq_norm_sq] using
    contractTensor_mixed_pair hμ hcf u u h h A B hA hAT hB hBT

end StressTensor.Unitarity
end
