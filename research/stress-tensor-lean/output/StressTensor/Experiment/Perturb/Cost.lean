module

public import StressTensor.Experiment.Perturb.Magnetic
public import StressTensor.Contact.CoarseScale
import UniqueCFT.Analysis.Signed.Convergence
import UniqueCFT.Observation.Entropy.Parameter
import Mathlib.Tactic.Positivity

/-! At fixed physical width each translated affine cell costs O(a³)
in the original spin law, uniformly in the crop parameter M ≥ 4. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Mixing (shiftReading)
open UniqueCFT.Signed (integral_product)
open StressTensor.Contact (coarseSide coarseSide_odd coarseSide_pos coarseSide_bounds
  coarse_width_tendsto)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {h M B a : ℝ} {A : Tensor} {s : ℕ}

theorem pair_bound {Γ : Measure SpinConfiguration} {F G : SpinConfiguration → ℝ}
    {C D : ℝ} (hF : L2Bound Γ F C) (hG : L2Bound Γ G D) :
    |∫ σ, F σ * G σ ∂Γ| ≤ C * D := by
  have he : (∫ σ, F σ * G σ ∂Γ) = ⟪hF.memLp.toLp F, hG.memLp.toLp G⟫ := by
    rw [← integral_product]
    apply integral_congr_ae
    filter_upwards [hF.memLp.coeFn_toLp, hG.memLp.coeFn_toLp] with σ h₁ h₂
    rw [h₁, h₂]
  rw [he, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hF.norm_le hG.norm_le (norm_nonneg _) hF.nonneg)

theorem fixed_cost (hB : 0 ≤ B)
    (hb : (∫ σ, Affine.affineIncrement ν s M A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2)
    (o : Site) :
    L2Bound ν.val.toMeasure (shiftReading o (Affine.fixed ν s M A))
      ((s:ℝ)^(-3:ℝ) * B) := by
  have hl := Affine.increment_local ν s M A
  have hi : L2Bound ν.val.toMeasure (shiftReading o (Affine.affineIncrement ν s M A)) B := by
    refine L2Bound.of_integral_le ((hl.shift o).memLp_two ν.val) hB ?_
    exact ((hl.square.integral_translate ν o).trans_le hb)
  have hf := hi.const_mul ((s:ℝ)^(-3:ℝ))
  rw [abs_of_nonneg (show 0 ≤ (s:ℝ)^(-3:ℝ) by positivity)] at hf
  exact hf

theorem width_cost (ha : 0 < a) (hh : 0 < h) (hs : 2 ≤ h*a⁻¹) :
    (coarseSide h a⁻¹ : ℝ)^(-3:ℝ) ≤ a^3 * ((h/2)⁻¹)^3 := by
  have hp : 0 < (coarseSide h a⁻¹ : ℝ) := by exact_mod_cast coarseSide_pos h a⁻¹
  have hl : h/2 ≤ a * (coarseSide h a⁻¹ : ℝ) := by
    rw [← div_le_iff₀' ha, div_right_comm, div_eq_mul_inv h a]
    exact (coarseSide_bounds hs).1
  rw [Real.rpow_neg hp.le, Real.rpow_ofNat, ← inv_pow, ← mul_pow, ← div_eq_mul_inv]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rwa [inv_eq_one_div, div_le_div_iff₀ hp (half_pos hh), one_mul]

theorem coarse_cost (hm : Affine.MassBound ν A) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ M : ℝ, 4 ≤ M → ∀ o : Site,
      L2Bound ν.val.toMeasure (shiftReading o (Affine.fixed ν (coarseSide h a⁻¹) M A))
        (a^3 * C) := by
  obtain ⟨B, hB, hb⟩ := hm
  refine ⟨((h/2)⁻¹)^3 * B, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((coarse_width_tendsto hh).comp tendsto_inv_nhdsGT_zero).eventually hb,
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hh).eventually (eventually_ge_atTop 2)]
    with a ha hq hs M hM o
  refine (fixed_cost hB (hq (coarseSide_odd _ _) M hM) o).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (width_cost ha hh hs) hB

theorem magnetic_cost (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) (f : Fin m → RealTest) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      L2Bound ν.val.toMeasure (Unit.magnetic z f a⁻¹) B := by
  obtain ⟨B, hB, hb⟩ := Unit.magnetic_bounded hl f
  refine ⟨B, hB, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually hb] with a ha hq
  exact L2Bound.of_integral_le (magnetic_memLp ν z f ha) hB.le hq

end StressTensor.Experiment.Perturb
end
