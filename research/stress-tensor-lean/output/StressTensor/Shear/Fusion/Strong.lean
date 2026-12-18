module

public import StressTensor.Shear.Fusion.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single-pair fusion into the *same* stress read on any prescribed
exterior cube. Translation and the shape of the cube do not affect
the coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint
open StressTensor.Primary (shear)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ)
    {D : ShellData μ} {W : Tensor → Space μ}

theorem shell_fusion (h : PairFrame hμ hcf.1 D) (hu : StressFrame hμ hcf.1 D W)
    (hc : ∀ e f : Point 2, radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
      component hcf.1 3 (pairState hcf.1 D e f) = c • W (shear e f)) :
    ShellFusion D Δ ((2:ℝ)^(2*Δ)*2^3*c) := by
  intro x ρ hρ e f he hf hd
  let A : Space μ →L[ℝ] Ambient μ :=
    (shiftLp hμ x).toContinuousLinearMap.comp ((cube ρ).comp
      ((move hcf.1 (-Real.log ρ)).toContinuousLinearMap.comp (sphere μ).subtypeL))
  have ht := (A.continuous.tendsto _).comp (h.limit hcf x hρ he hf hd)
  have hw : A (((2:ℝ)^(2*Δ)*2^3*(ρ^3)⁻¹) • component hcf.1 3 (pairState hcf.1 D e f)) =
      ((2:ℝ)^(2*Δ)*2^3*c) • D.stress x ρ (shear e f) := by
    rw [hc e f he hf hd,hu.image x ρ hρ,profile,map_smul,map_smul,map_smul,map_smul,smul_smul,
      smul_smul]
    congr 1
    ring
  rw [hw] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hρ))] with r hr hr'
  have hb : 2*r ≤ ρ := by linarith only [show r < ρ/2 from hr']
  rw [Function.comp_apply,map_smul,h.forecast hcf x hr he hf hb]
  rfl

theorem exists_fusion (h : PairFrame hμ hcf.1 D) (hu : StressFrame hμ hcf.1 D W)
    (hsim : Simple hμ hcf.1) (hvis : Visible hcf.1 D) :
    ∃ c : ℝ, c ≠ 0 ∧ ShellFusion D Δ c := by
  obtain ⟨c,hc,he⟩ := frame_coefficient hcf h hu hsim hvis
  exact ⟨_,mul_ne_zero (by positivity) hc,shell_fusion hcf h hu he⟩

end StressTensor.Shear.Fusion
end
