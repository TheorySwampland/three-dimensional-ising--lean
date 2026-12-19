module

public import StressTensor.IsingIII.Covariance.Template.Basic
public import StressTensor.IsingIII.Covariance.Summable
import StressTensor.Template
import StressTensor.Agreement.Main
import StressTensor.Contact.Test
import UniqueCFT.Lattice.TwoPoint.Slope

/-! A moving stress law on symmetric traceless matrices bounds every
component of the covariance, including overlapping lattice stencils. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Template.Upper

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {C : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.TwoPoint (tendsto_lattice_radius lattice_radius_bounds)
open StressTensor.Conservation (stf stf_symm stf_trace)

/-- The symmetric traceless projection leaves every reading unchanged. -/
theorem contract_stf (hB : IsFixed ν B r) (σ : SpinConfiguration) (x : Site) (A : Tensor) :
    contract (stf A) (B σ x) = contract A (B σ x) := by
  have hadd (P Q : Tensor) :
      contract (P + Q) (B σ x) = contract P (B σ x) + contract Q (B σ x) := by
    simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have htr : contract A.transpose (B σ x) = contract A (B σ x) := by
    unfold contract
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, (hB.symmetric σ x).apply i j]
  rw [stf, hadd, contract_smul_left, hadd, htr, contract_smul_left, contract_one, hB.trace]
  ring

/-- The product-norm sphere is a compact family of separated positions. -/
theorem sphere_bound (hB : IsFixed ν B r) (hm : HasMoving ν B C) (A D : Tensor) :
    ∃ M : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : Site, ‖latticePoint a x‖ = 1 →
      |pair ν B A D x / a ^ 6| ≤ M := by
  have he : pair ν B (stf A) (stf D) = pair ν B A D := by
    funext x
    simp only [pair, contract_stf hB]
  have hs : IsCompact (Metric.sphere (0 : Point 2) 1 ×ˢ ({0} : Set (Config 2 0))) :=
    (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨M, hM⟩ := Agreement.compact_bound (m := 0) hs
    (fun a v => pair ν B A D v.1 / a ^ 6) (by
      intro p hp v hv
      have hy : p.1 ≠ 0 := by
        have h := Metric.mem_sphere.mp hp.1
        intro h₀
        simp [h₀] at h
      rw [← he]
      exact ⟨_, hm p.1 hy _ _ (stf_symm A) (stf_trace A) (stf_symm D) (stf_trace D)
        (fun a => (v a).1) hv.fst_nhds⟩)
  refine ⟨M, ?_⟩
  filter_upwards [hM] with a ha x hx
  exact ha (x, Fin.elim0) ⟨Metric.mem_sphere.mpr ((dist_zero_right _).trans hx),
    Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩

/-- The same bound covers the finitely many near pairs without requiring
a scaling formula on the diagonal. -/
theorem decay (hB : IsFixed ν B r) (hm : HasMoving ν B C) (A D : Tensor) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Site, |pair ν B A D x| ≤ M / (1 + radius (latticePoint 1 x)) ^ 6 := by
  obtain ⟨M, hM⟩ := sphere_bound hB hm A D
  let f (x : Site) := |pair ν B A D x| * (1 + radius (latticePoint 1 x)) ^ 6
  have ha : Tendsto (fun x : Site => (latticeRadius x : ℝ)⁻¹) cofinite (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_lattice_radius
  have hf : ∀ᶠ x : Site in cofinite, f x ≤ M * 4 ^ 6 := by
    filter_upwards [tendsto_lattice_radius.eventually_ge_atTop 1, ha.eventually hM] with x hx h
    have hr : 0 < (latticeRadius x : ℝ) := zero_lt_one.trans_le hx
    have he := h x (by rw [Contact.physical_norm (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'])
    rw [inv_pow, div_inv_eq_mul, abs_mul, abs_of_pos (pow_pos hr _)] at he
    obtain ⟨hl, hu⟩ := lattice_radius_bounds x
    have h₁ : 0 ≤ 1 + radius (latticePoint 1 x) := by linarith only [hl, hr]
    have h₂ : 1 + radius (latticePoint 1 x) ≤ (latticeRadius x : ℝ) * 4 := by
      linarith only [hu, hx]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 6) (abs_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  obtain ⟨N, hN⟩ := ((eventually_cofinite.mp hf).image f).bddAbove
  refine ⟨max 1 (max (M * 4 ^ 6) N), lt_max_of_lt_left zero_lt_one, fun x => ?_⟩
  have hr : 0 ≤ radius (latticePoint 1 x) := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  by_cases hx : f x ≤ M * 4 ^ 6
  · exact hx.trans (le_max_left _ _)
  exact (hN (Set.mem_image_of_mem f hx)).trans (le_max_right _ _)

theorem summable_pair (hB : IsFixed ν B r) (hm : HasMoving ν B C) (A D : Tensor) :
    Summable (fun x => |pair ν B A D x|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ =>
    le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)))
    (weighted_of_decay (decay hB hm A D))

end StressTensor.IsingIII.Covariance.Template.Upper
