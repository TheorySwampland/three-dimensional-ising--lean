module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
import StressTensor.Agreement.Main
import StressTensor.Contact.Test
import UniqueCFT.Lattice.TwoPoint.Slope

/-! The moving two-point law bounds the lattice covariance on a rescaled
unit sphere. The remaining finitely many displacements include the diagonal. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.TwoPoint (tendsto_lattice_radius lattice_radius_bounds)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor}

/-- Both stress slots scale by the inverse cube of the spacing. -/
theorem pair_at_origin (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (A D : Tensor) (a : ℝ) (x : Site) :
    latticeMoment ν z ℓ a ![0, x] Fin.elim0 ![A, D] =
      latticeCovariance ν ℓ A D x / a ^ 6 := by
  simp only [latticeMoment, latticeCovariance, Fin.prod_univ_two, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, div_mul_div_comm, ← pow_add,
    integral_div]

/-- Compactness on the unit sphere in the product norm makes the moving
two-point bound uniform over all lattice directions. -/
theorem sphere_bound (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : Site, ‖latticePoint a x‖ = 1 →
      |latticeMoment ν z ℓ a ![0, x] Fin.elim0 ![A, D]| ≤ M := by
  have hs : IsCompact (Metric.sphere (0 : Point 2) 1 ×ˢ ({0} : Set (Config 2 0))) :=
    (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨M, hM⟩ := Agreement.compact_bound (m := 0) hs
    (fun a r => latticeMoment ν z ℓ a ![0, r.1] Fin.elim0 ![A, D]) (by
      intro p hp v hv
      have hy : p.1 ≠ 0 := by
        have he := Metric.mem_sphere.mp hp.1
        intro h
        simp [h] at he
      exact ⟨_, (ht p.1 hy A D hA htA hD htD).2 (fun a => (v a).1) hv.fst_nhds⟩)
  refine ⟨M, ?_⟩
  filter_upwards [hM] with a ha x hx
  exact ha (x, Fin.elim0) ⟨Metric.mem_sphere.mpr ((dist_zero_right _).trans hx),
    Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩

/-- Rescale by the largest coordinate, then compare to Euclidean distance.
The estimate here only concerns sites escaping every finite box. -/
theorem far_bound (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    ∃ M : ℝ, ∀ᶠ x : Site in cofinite,
      |latticeCovariance ν ℓ A D x| * (1 + radius (latticePoint 1 x)) ^ 6 ≤ M := by
  obtain ⟨M, hM⟩ := sphere_bound ht hA htA hD htD
  have ha : Tendsto (fun x : Site => (latticeRadius x : ℝ)⁻¹) cofinite (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_lattice_radius
  refine ⟨M * 4 ^ 6, ?_⟩
  filter_upwards [tendsto_lattice_radius.eventually_ge_atTop 1, ha.eventually hM] with x hx h
  have hr : 0 < (latticeRadius x : ℝ) := zero_lt_one.trans_le hx
  have he := h x (by rw [Contact.physical_norm (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'])
  rw [pair_at_origin, inv_pow, div_inv_eq_mul, abs_mul, abs_of_pos (pow_pos hr _)] at he
  obtain ⟨hl, hu⟩ := lattice_radius_bounds x
  have h₁ : 0 ≤ 1 + radius (latticePoint 1 x) := by linarith only [hl, hr]
  have h₂ : 1 + radius (latticePoint 1 x) ≤ (latticeRadius x : ℝ) * 4 := by
    linarith only [hu, hx]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 6) (abs_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The finite exceptional set requires no separation or sign restriction.
In particular its maximum controls coincident and overlapping stencils. -/
theorem decay (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Site, |latticeCovariance ν ℓ A D x| ≤
      M / (1 + radius (latticePoint 1 x)) ^ 6 := by
  let f (x : Site) := |latticeCovariance ν ℓ A D x| * (1 + radius (latticePoint 1 x)) ^ 6
  obtain ⟨M, hM⟩ := far_bound ht hA htA hD htD
  obtain ⟨B, hB⟩ := ((eventually_cofinite.mp hM).image f).bddAbove
  refine ⟨max 1 (max M B), lt_max_of_lt_left zero_lt_one, fun x => ?_⟩
  have hr : 0 ≤ radius (latticePoint 1 x) := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  by_cases hx : f x ≤ M
  · exact hx.trans (le_max_left _ _)
  exact (hB (Set.mem_image_of_mem f hx)).trans (le_max_right _ _)

end StressTensor.IsingIII.Covariance
