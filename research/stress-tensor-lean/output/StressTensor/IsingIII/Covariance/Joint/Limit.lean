module

public import StressTensor.IsingIII.Covariance.Joint.Domination
public import StressTensor.IsingIII.Covariance.Joint.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pass the two lattice coordinates to the full continuum product.
The same domination proves convergence in absolute value as well. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {g : Site → ℝ} {F G : Point 2 × Point 2 → ℝ}

/-- Absolute summability at each mesh and convergence of both signed
and absolute sums on the product space. -/
theorem joint_limit
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ z : Site, |g z| ≤ B / (1 + radius (latticePoint 1 z)) ^ 6)
    (hF : Controlled F)
    (hl : ∀ p : Point 2 × Point 2, p.2 ≠ 0 →
      Tendsto (fun a => step g F a p) (𝓝[>] 0) (𝓝 (G p))) :
    (∀ a : ℝ, 0 < a → Summable (fun z => |table g F a z|)) ∧
    Integrable G volume ∧
    Tendsto (fun a : ℝ => ∑' z, table g F a z) (𝓝[>] 0) (𝓝 (∫ p, G p)) ∧
    Tendsto (fun a : ℝ => ∑' z, |table g F a z|) (𝓝[>] 0) (𝓝 (∫ p, |G p|)) := by
  have hs (a : ℝ) (ha : 0 < a) := summable_table hg hF ha
  have hi (a : ℝ) (ha : 0 < a) := integral_step ha (hs a ha)
  obtain ⟨b, hb, hd⟩ := domination hg hF
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hm := hpos.mono fun a ha => (hi a ha).1.aestronglyMeasurable
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hbound := hsmall.mono fun a ha => hd a ha.1 ha.2.le
  have ht := ae_relative_ne.mono hl
  refine ⟨hs, ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hs'⟩ := exists_seq_forall_of_frequently (hm.and hbound).frequently
    have hl' : ∀ᵐ p ∂volume, Tendsto (fun i => step g F (u i) p) atTop (𝓝 (G p)) :=
      ht.mono fun _ h => h.comp hu
    exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hs' i).1) hl',
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral (fun i => (hs' i).2) hl'⟩
  · exact (tendsto_integral_filter_of_dominated_convergence b hm hbound hb ht).congr'
      (hpos.mono fun a ha => (hi a ha).2)
  · have hm' := hpos.mono fun a ha => (hi a ha).1.abs.aestronglyMeasurable
    have hd' : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂volume, ‖|step g F a p|‖ ≤ b p := by
      simpa only [Real.norm_eq_abs, abs_abs] using hbound
    exact (tendsto_integral_filter_of_dominated_convergence b hm' hd' hb
      (ht.mono fun _ h => h.abs)).congr' (hpos.mono fun a ha => integral_abs_step ha (hs a ha))

end StressTensor.IsingIII.Covariance.Joint
end
