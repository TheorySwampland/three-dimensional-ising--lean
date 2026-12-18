module

public import StressTensor.Extraction.Window
import Mathlib.Tactic.Ring

/-! Quantitative radial estimate for the full tensor, with a common
gain independent of the polarization or of the choice of window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Extraction

open Filter UniqueCFT.Radial UniqueCFT.CompactBound
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem radial_error :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ U : Window hμ, ∀ A : Tensor,
      ‖S hcf.1 t (U.read A) - exp (-t*3) • component hcf.1 3 (U.read A)‖ ≤
        exp (-t*(3+δ)) * ‖U.read A‖ := by
  let T := S hcf.1 1
  let hf := finite_levels hμ hcf 3
  obtain ⟨δ,hδ,hg⟩ := gap (finite_levels hμ hcf) 3
  refine ⟨δ,hδ,fun t ht U A => ?_⟩
  have hr := remainder (S_compact hμ hcf.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (fun _ _ hx he => eigen_bounds hμ hcf hx he) ht
    (A := S hcf.1 t) (fun _ _ hm => mode_of_one hμ hcf hm t ht)
    (fun d => hf.mem_toFinset (a := d)) hg (U.read A)
  rw [Finset.sum_eq_single (3 : ℝ)] at hr
  · exact hr
  · intro d hd hne
    change exp (-t*d) • component hcf.1 d (U.read A) = 0
    rw [U.below hcf ((hf.mem_toFinset.mp hd).2.1.lt_of_ne hne), smul_zero]
  · intro hnot
    have hz : component hcf.1 3 (U.read A) = 0 := by
      by_contra hne
      exact hnot (hf.mem_toFinset.mpr ⟨by norm_num,le_rfl,_,hne,proj_eigen T 3 (U.read A)⟩)
    change exp (-t*3) • component hcf.1 3 (U.read A) = 0
    rw [hz,smul_zero]

theorem normalized_error :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ U : Window hμ, ∀ A : Tensor,
      ‖exp (3*t) • S hcf.1 t (U.read A) - component hcf.1 3 (U.read A)‖ ≤
        exp (-(δ*t)) * ‖U.read A‖ := by
  obtain ⟨δ,hδ,hb⟩ := radial_error hμ hcf
  refine ⟨δ,hδ,fun t ht U A => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hb t ht U A) (exp_pos (3*t)).le
  rw [← Real.norm_of_nonneg (exp_pos (3*t)).le,← norm_smul,
    smul_sub,smul_smul,← Real.exp_add,show 3*t + -t * 3 = 0 by ring,
    Real.exp_zero,one_smul,Real.norm_of_nonneg (exp_pos (3*t)).le,← mul_assoc,
    ← Real.exp_add,show 3*t + -t*(3+δ) = -(δ*t) by ring] at h
  exact h

variable {hμ} (U : Window hμ)

theorem Window.scaled_limit (A : Tensor) :
    Tendsto (fun t : ℝ => exp (3*t) • S hcf.1 t (U.read A)) atTop
      (𝓝 (component hcf.1 3 (U.read A))) := by
  obtain ⟨δ,hδ,he⟩ := normalized_error hμ hcf
  have ht : Tendsto (fun t : ℝ => exp (-(δ*t))*‖U.read A‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,id_eq,zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).mul_const ‖U.read A‖
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h₀
  rw [dist_eq_norm]
  exact he t h₀ U A

end StressTensor.Extraction
end
