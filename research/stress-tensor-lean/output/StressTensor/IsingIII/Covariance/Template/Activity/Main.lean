module

public import StressTensor.IsingIII.Covariance.Template.Activity.Packing
public import StressTensor.IsingIII.Covariance.Template.Activity.Patch

/-! A nonvanishing local flip provides a positive density of active
blocks for the smeared observable on the original spin configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Activity

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor}
    {r : ℕ} {H : Point 2 → Tensor}

/-- The gap is capped at one and is independent of the mesh,
block center and exterior configuration. -/
theorem active (hB : IsFixed ν B r) (hH : IsTensorTest H)
    (hv : ∃ (u : Point 2) (σ : SpinConfiguration), (∑ x ∈ box r,
      (contract (B σ x) (H u) - contract (B (toggle {0} σ) x) (H u))) ≠ 0) :
    ∃ d D : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < D ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site,
      D / a ^ 3 ≤ (s.card : ℝ) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Block.apart (2 * r) x y) ∧
      ∀ x ∈ s, Block.Active (2 * r) (templateSum B H a) d x := by
  obtain ⟨u, σ, hg⟩ := hv
  obtain ⟨d, ρ, hd, hd', hρ, hs⟩ := stable_gap hH u σ hg
  obtain ⟨D, hD, hp⟩ := packing (2 * r) u hρ
  refine ⟨d, D, hd, hd', hD, ?_⟩
  filter_upwards [hp, Ioo_mem_nhdsGT hρ] with a ha hsmall
  obtain ⟨s, hn, hsep, hball⟩ := ha
  exact ⟨s, hn, hsep, fun x hx =>
    active_of_gap hB hsmall.1 hH σ (hs a hsmall.1 hsmall.2 _ (hball x hx))⟩

end StressTensor.IsingIII.Covariance.Template.Activity
end
