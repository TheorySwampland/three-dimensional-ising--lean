module

public import StressTensor.Joint.Fusion.Pair
public import StressTensor.Kernel.Main

/-! A one-pair exterior limit suffices for fusion in every separated
background, with the identical coefficient and stress polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ} {D : ShellData μ}
    {K : MixedKernel} {Δ c : ℝ}

theorem ShellFusion.fusion (hf : ShellFusion D Δ c) (hc : Coherent D)
    (hK : Represents D K) : Primary.Fusion Δ K c := by
  intro k m x y b hs A e f he hh hef
  obtain ⟨ρ,hρ,hxy⟩ := apart_mixed hs
  have h : Room x y b ρ := ⟨hρ,hxy⟩
  obtain ⟨G,hu,hG⟩ := h.test hc A
  have ht := (hf b ρ hρ e f he hh hef).inner (𝕜 := ℝ) (tendsto_const_nhds (x := G))
  rw [real_inner_smul_left, ← h.head hs hK hG] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < ρ / 2 by positivity))] with r hr hr'
  rw [real_inner_smul_left, inner_sub_left, Primary.pair, Primary.pair,
    h.magnetic hc hK hu hG he hr hr', h.magnetic hc hK hu hG hh hr hr']
  ring

theorem Strong.coherent (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) : Coherent D := by
  obtain ⟨_,⟨w⟩⟩ := exists_sample (ν := ν) hl
  exact h.laws w (Kernel.cubic w hs)

theorem Strong.fusion (h : Strong ν p μ z L D) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (hK : Represents D K) (hf : ShellFusion D Δ c) :
    Primary.Fusion Δ K c := hf.fusion (h.coherent hl hs) hK

end StressTensor.Joint
end
