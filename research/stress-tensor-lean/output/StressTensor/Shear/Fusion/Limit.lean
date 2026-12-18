module

public import StressTensor.Shear.Fusion.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Passing from the low-mode expansion to the full magnetic-pair limit
on an arbitrary exterior Euclidean sphere and then on a lattice cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Primary.Frame
open StressTensor.Primary (shear)
open Real (exp log)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    {D : ShellData μ} {W : Tensor → Space μ} {e f : Point 2}

/-- Translation covariance of the exterior record as a Hilbert projection.
Only the support of its tests is transported. -/
theorem translate_cube (x : Point 2) (ρ : ℝ) (F : Ambient μ) :
    (KernelScale.space μ (exterior x ρ)).starProjection F =
      shiftLp hμ x (cube ρ (shiftLp hμ (-x) F)) := by
  have hin {G : Ambient μ} (hG : G ∈ KernelScale.space μ (exterior x ρ)) :
      shiftLp hμ (-x) G ∈ KernelScale.space μ {y | ρ < ‖y‖} := by
    refine localSpace_mono μ ?_ (shiftLp_local hμ (-x) hG)
    rintro _ ⟨y,hy,rfl⟩
    change ρ < dist y x at hy
    simpa only [Set.mem_ofPred_eq,dist_eq_norm,sub_eq_add_neg] using hy
  have hout {G : Ambient μ} (hG : G ∈ KernelScale.space μ {y | ρ < ‖y‖}) :
      shiftLp hμ x G ∈ KernelScale.space μ (exterior x ρ) := by
    refine localSpace_mono μ ?_ (shiftLp_local hμ x hG)
    rintro _ ⟨y,hy,rfl⟩
    change ρ < dist (y+x) x
    simpa only [dist_eq_norm,add_sub_cancel_right] using! (show ρ < ‖y‖ from hy)
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (hout ((KernelScale.space μ {y | ρ < ‖y‖}).starProjection_apply_mem _)) ?_
  intro G hG
  rw [← (shiftLp hμ (-x)).inner_map_map,map_sub,shiftLp_add,neg_add_cancel,shiftLp_zero]
  exact starProjection_inner_eq_zero _ _ (hin hG)

variable {hμ}

theorem PairFrame.scaled (h : PairFrame hμ hcf.1 D)
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    Tendsto (fun t : ℝ => exp (3*t) • S hcf.1 t (pairState hcf.1 D e f))
      atTop (𝓝 (component hcf.1 3 (pairState hcf.1 D e f))) := by
  refine propagate (P := fun e f =>
    Tendsto (fun t : ℝ => exp (3*t) • S hcf.1 t (pairState hcf.1 D e f))
      atTop (𝓝 (component hcf.1 3 (pairState hcf.1 D e f)))) ?_
      (scaled_limit hcf (exclusion hμ hcf) h.sector) he hf hd
  intro w u v hu hv _ H
  rw [h.reflect_state w hu hv,← component_reflect hμ hcf]
  refine (((reflect hμ w).continuous.tendsto _).comp H).congr fun t => ?_
  rw [Function.comp_apply,map_smul,reflect_S]

theorem PairFrame.record_scale (h : PairFrame hμ hcf.1 D)
    (x : Point 2) (hr : 0 < r) (he : radius e = 1) (hf : radius f = 1) (hb : 2*r ≤ ρ) :
    S hcf.1 (log ρ-log (2*r)) (pairState hcf.1 D e f) =
      r^(2*Δ) • shell hcf.1 ρ (shiftLp hμ (-x) (difference D x e f r)) := by
  have hmem : shiftLp hμ (-x) (difference D x e f r) ∈ localSpace μ (inside (2*r)) := by
    rw [difference,map_sub]
    exact Submodule.sub_mem _ (h.supported x e r he hr) (h.supported x f r hf hr)
  rw [shell_grow hμ hcf (mul_pos zero_lt_two hr) hb hmem,← map_smul,
    difference,map_sub,map_sub,smul_sub,h.scale x e r he hr,h.scale x f r hf hr]
  rfl

private theorem time_limit (ρ : ℝ) :
    Tendsto (fun r : ℝ => log ρ - log (2*r)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (log ρ - log 2 - b))] with r hr ht
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (show 0 < r from hr).ne']
  linarith

private theorem scale_eq (Δ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) :
    (2:ℝ)^(2*Δ) * 2^3 * (ρ^3)⁻¹ * (exp (3*(log ρ-log (2*r))) * r^(2*Δ)) =
      (2*r)^(2*Δ) / r^3 := by
  rw [show 3*(log ρ-log (2*r)) = -(-(log ρ-log (2*r))*3) by ring,
    Real.exp_neg,exponential_cube (mul_pos zero_lt_two hr) hρ,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  field_simp

theorem PairFrame.limit (h : PairFrame hμ hcf.1 D) (x : Point 2)
    (hρ : 0 < ρ) (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    Tendsto (fun r : ℝ => ((2*r)^(2*Δ)/r^3) •
      shell hcf.1 ρ (shiftLp hμ (-x) (difference D x e f r))) (𝓝[>] 0)
      (𝓝 (((2:ℝ)^(2*Δ)*2^3*(ρ^3)⁻¹) • component hcf.1 3 (pairState hcf.1 D e f))) := by
  have ht := (h.scaled hcf he hf hd).comp (time_limit ρ)
  refine (ht.const_smul ((2:ℝ)^(2*Δ)*2^3*(ρ^3)⁻¹)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (half_pos hρ))] with r hr hr'
  have hb : 2*r ≤ ρ := by linarith only [show r < ρ/2 from hr']
  rw [Function.comp_apply,h.record_scale hcf x hr he hf hb,smul_smul (exp _),
    smul_smul,scale_eq Δ hr hρ]

theorem PairFrame.forecast (h : PairFrame hμ hcf.1 D)
    (x : Point 2) (hr : 0 < r) (he : radius e = 1) (hf : radius f = 1) (hb : 2*r ≤ ρ) :
    D.pairForecast x e r ρ - D.pairForecast x f r ρ =
      shiftLp hμ x (cube ρ (move hcf.1 (-log ρ)
        (shell hcf.1 ρ (shiftLp hμ (-x) (difference D x e f r))).val)) := by
  have hmem : shiftLp hμ (-x) (difference D x e f r) ∈ localSpace μ (inside ρ) := by
    rw [difference,map_sub]
    exact inside_mono hb (Submodule.sub_mem _ (h.supported x e r he hr) (h.supported x f r hf hr))
  rw [← predict_eq hμ hcf ((mul_pos zero_lt_two hr).trans_le hb) hmem,cube_predict,
    ← translate_cube hμ,difference,map_sub]
  rfl

end StressTensor.Shear.Fusion
end
