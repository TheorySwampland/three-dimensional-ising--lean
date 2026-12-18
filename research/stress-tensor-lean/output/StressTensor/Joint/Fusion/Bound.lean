module

public import StressTensor.Joint.Fusion.Basic
public import StressTensor.Joint.Realization
import Mathlib.MeasureTheory.Measure.Prod

/-! The canonical point representatives are essentially bounded on
every fixed positive shell. Their pair products define true L² vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ} {D : ShellData μ}
    {a : ℕ → ℝ} {ρ r : ℝ}

theorem exists_sample (hl : IsFullScalingLimit ν p μ) :
    ∃ a : ℕ → ℝ, Nonempty (Realization ν p a μ) := by
  obtain ⟨b, _, hb, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨t, _, hw⟩ := exists_realization (ν := ν)
    (hl.isSubsequentialScalingLimit (a := b) ⟨hb,ht⟩)
  exact ⟨b ∘ t, hw⟩

theorem round_tendsto (w : Realization ν p a μ) (x : Point 2) :
    Tendsto (fun j => latticePoint (a j) (roundSite (a j) x)) atTop (𝓝 x) :=
  (sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ => nearest _) 0).comp
    (tendsto_nhdsWithin_iff.mpr ⟨w.limit.1.2, Eventually.of_forall w.limit.1.1⟩)

def Capped (u : Lp ℝ 2 μ.toMeasure) : Prop := ∃ C : ℝ, ∀ᵐ φ ∂μ.toMeasure, |u φ| ≤ C

theorem limit_capped (w : Realization ν p a μ)
    {o : ℕ → Site} {F : ℕ → SpinConfiguration → ℝ}
    (hf : ∀ j, SpinLocal (stencil (o j)) (F j))
    {v : ℝ → Lp ℝ 2 μ.toMeasure}
    (ht : ∀ s : ℝ, 0 < s →
      Tendsto (fun j => pull w j s (hf j)) atTop (𝓝 (bulkMap μ (v s))))
    (hρ : 0 < ρ) : Capped (μ := μ) (v ρ) := by
  obtain ⟨C,hC⟩ := forecast_cap w hf ht hρ
  have hb : ∀ᵐ ω ∂law μ, |v ρ ω.1| ≤ C :=
    cap_limit (forecast_convergence w hf (ht ρ hρ))
      (hC.mono fun j hj ω => hj (w.spin j ω))
  refine ⟨C, ?_⟩
  unfold law at hb
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with φ hφ
  obtain ⟨_,h⟩ := hφ.exists
  exact h

variable (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
include h hl

theorem Strong.stress_capped (x : Point 2) (hρ : 0 < ρ) (A : Tensor) :
    Capped (μ := μ) (D.stress x ρ A) := by
  obtain ⟨a,⟨w⟩⟩ := exists_sample (ν := ν) hl
  exact limit_capped w (fun j => stress_local (L (a j)⁻¹) (a j) (roundSite (a j) x) A)
    (v := fun s => D.stress x s A)
    (fun s hs => (h w x _ (round_tendsto w x) s hs).1 A) hρ

theorem Strong.magnetic_capped (x : Point 2) (hρ : 0 < ρ) :
    Capped (μ := μ) (D.magnetic x ρ) := by
  obtain ⟨a,⟨w⟩⟩ := exists_sample (ν := ν) hl
  exact limit_capped w (fun j => magnetic_local z (a j) (roundSite (a j) x))
    (v := D.magnetic x) (fun s hs => (h w x _ (round_tendsto w x) s hs).2) hρ

theorem Strong.pair_mem (x e : Point 2) (hr : 0 < r) :
    MemLp (D.pairProduct x e r) 2 μ.toMeasure := by
  obtain ⟨C,hC⟩ := h.magnetic_capped hl (x + r • e) (show 0 < r / 16 by positivity)
  obtain ⟨B,hB⟩ := h.magnetic_capped hl (x - r • e) (show 0 < r / 16 by positivity)
  refine MemLp.of_bound ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) (C * B) ?_
  filter_upwards [hC,hB] with φ hc hb
  rw [Real.norm_eq_abs, ShellData.pairProduct, abs_mul]
  exact mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem Strong.pair_ae (x e : Point 2) (hr : 0 < r) :
    D.pairVector x e r =ᵐ[μ.toMeasure] D.pairProduct x e r := by
  have hm := h.pair_mem hl x e hr
  rw [ShellData.pairVector, dite_eq_left hm]
  exact hm.coeFn_toLp

end StressTensor.Joint
end
