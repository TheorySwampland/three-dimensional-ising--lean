module

public import StressTensor.TwoPoint.Span
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The separated stress two-point formula follows from primary covariance
and multilinearity alone. Positivity of the resulting coefficient and
convergence for moving lattice sites are separate analytic statements. -/

@[expose] public section
noncomputable section
namespace StressTensor.TwoPoint

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)

variable {K : MixedKernel} {Δ : ℝ}

/-- The tensor shape applies on any distinct pair. The second slot is
traceless, the first is symmetric. No condition on the trace of the
first slot or on the antisymmetric part of the second slot is needed. -/
theorem formula (hp : IsPrimary Δ K) {x y : Point 2} (hxy : x ≠ y) (A B : Tensor)
    (hA : A.IsSymm) (hB : B.trace = 0) :
    K 2 0 ![x,y] Fin.elim0 ![A,B] =
      coefficient K / radius (y-x) ^ 6 * contract A (transform (inversionMatrix (y-x)) B) := by
  have hne := sub_ne_zero.mpr (Ne.symm hxy)
  have hr := radius_pos_of_ne _ hne
  obtain ⟨Q, hQ, hdir⟩ := UniqueCFT.exists_orthogonal_direction axis_radius hne
  have hQt : Q.transpose.transpose * Q.transpose = 1 := by
    rw [transpose_transpose, mul_eq_one_comm]
    exact hQ
  have he (C : Tensor) : transform Q (transform Q.transpose C) = C := by
    rw [transform_comp, mul_eq_one_comm.mp hQ, transform_id]
  have h := pair_similarity hp axis_ne.symm hQ x hr (transform Q.transpose A)
    (transform Q.transpose B)
  rw [mulVec_zero, smul_zero, zero_add, hdir, sub_add_cancel, he, he,
    reference_formula hp _ _ (transform_symm _ hA) ((transform_trace hQt _).trans hB)] at h
  have hc := contract_transform hQ (transform Q.transpose A)
    (transform (inversionMatrix axis) (transform Q.transpose B))
  have hm : inversionMatrix (Q *ᵥ axis) = inversionMatrix (y-x) := by
    rw [← hdir, reflection_scale hr.ne']
  rw [he, ← reflection_transport hQ, hm, he] at hc
  change pair K x y A B = _
  rw [h, ← hc]
  ring

/-- Precisely the separated equality of the challenge's TT clause,
with one constant working for all displacements and polarizations. -/
theorem exists_formula (hp : IsPrimary Δ K) :
    ∃ C : ℝ, ∀ (y : Point 2), y ≠ 0 → ∀ A B : Tensor,
      A.IsSymm → A.trace = 0 → B.IsSymm → B.trace = 0 →
      K 2 0 ![0, y] Fin.elim0 ![A, B] =
        C / radius y ^ 6 * contract A (transform (inversionMatrix y) B) := by
  refine ⟨coefficient K, ?_⟩
  intro y hy A B hA _ _ hB
  simpa only [sub_zero] using formula hp (Ne.symm hy) A B hA hB

end StressTensor.TwoPoint
end
