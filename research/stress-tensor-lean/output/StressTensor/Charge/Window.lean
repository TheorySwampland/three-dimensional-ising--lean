module

public import StressTensor.Charge.Window.Test

/-! Construction of the Ward profile. A scalar cutoff on the squared
Euclidean radius is identically one near the first probe and zero near
the second. The stress window is the resulting strain minus the scalar
part, so the kernel is sampled on an annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- Compact dilation and magnetic probes, with the exact two Ward
responses and their integrals in scaled coordinates. -/
theorem exists_window (Δ : ℝ) : ∃ (χ : ℝ → ℝ) (f F : Point 2 → ℝ), Window Δ χ f F := by
  obtain ⟨χ, hs, hi, ho⟩ := Window.cutoff_exists
  obtain ⟨f, hfs, hfc, hfm, hfn⟩ := Window.probe_exists
  refine ⟨χ, f, Window.response Δ f, hs, hi, ho, hfc, hfs.continuous, hfm,
    Window.response_compact hfc Δ, Window.response_continuous hfs Δ,
    Window.response_integral hfs hfc hfm Δ, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1 / 4 at ht'
  obtain ⟨a, ha⟩ := Window.rescale_exists hfs hfc ht 0
  obtain ⟨b, hb⟩ := Window.rescale_exists hfs hfc ht e
  simp only [zero_add] at ha
  obtain ⟨v, hv, he⟩ := Window.exists_velocity hs ho ht
  let H := fun x => strain v x - Window.cutoff χ t x • (1 : Tensor)
  have hv' := Ward.strain_test hv
  refine ⟨a, b, v, H, Window.cutoff χ t, hv, hv',
    Window.subtract_scalar_test hv' (Window.cutoff_compact ho ht) (Window.cutoff_smooth hs t),
    fun x => (sub_add_cancel _ _).symm, fun u => ?_, ha, hb,
    Window.ward_near Δ hi hfn ht ht' he ha, Window.ward_far Δ ho hfn ht ht' he hb⟩
  unfold H
  rw [Window.strain_scaled hs ht he, add_sub_cancel_right]

end StressTensor.Charge
end
