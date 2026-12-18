module

public import StressTensor.Bump.Tensor
public import StressTensor.Mollifier.Exchange
public import StressTensor.Mollifier.Limit

/-! Recover a compact tensor reading by integrating the translated
polarized radial windows and passing to all positive radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology Pointwise

variable {H : Point 2 → Tensor} {L : (Point 2 → Tensor) → ℝ}
    {K : Set (Point 2)} {N : ℕ} {δ r : ℝ}

theorem exchange (ho : Mollifier.Order L K N) (hL : Mollifier.Linear L) (hK : IsCompact K)
    (hH : IsTensorTest H) (hr : 0 < r) (hsub : tsupport H + closedBall 0 (r / 2) ⊆ K) :
    Integrable (fun t => L (tensor r t (H t))) volume ∧
      L (Mollifier.smear (φ r) H) = ∫ t, L (tensor r t (H t)) :=
  ho.exchange hL hK hH (unit_half hr) hsub

theorem eventually_exchange (ho : Mollifier.Order L K N) (hL : Mollifier.Linear L)
    (hK : IsCompact K) (hH : IsTensorTest H) (hδ : 0 < δ)
    (hsub : tsupport H + closedBall 0 δ ⊆ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (fun t => L (tensor r t (H t))) volume ∧
      L (Mollifier.smear (φ r) H) = ∫ t, L (tensor r t (H t)) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with r hr hrδ
  exact exchange ho hL hK hH hr ((Set.add_subset_add Set.Subset.rfl
    (closedBall_subset_closedBall ((half_le_self (le_of_lt hr)).trans (le_of_lt hrδ)))).trans hsub)

theorem tendsto_exchange (ho : Mollifier.Order L K N) (hL : Mollifier.Linear L)
    (hK : IsCompact K) (hH : IsTensorTest H) (hδ : 0 < δ)
    (hsub : tsupport H + closedBall 0 δ ⊆ K) :
    Tendsto (fun r => ∫ t, L (tensor r t (H t))) (𝓝[>] 0) (𝓝 (L H)) :=
  (ho.bump hL hH hδ hsub).congr' ((eventually_exchange ho hL hK hH hδ hsub).mono
    fun _ h => h.2)

/-- The order and bound may depend on the compact neighborhood. -/
theorem recover (ho : ∀ K : Set (Point 2), IsCompact K → ∃ N, Mollifier.Order L K N)
    (hL : Mollifier.Linear L) (hH : IsTensorTest H) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (fun t => L (fun y => φ r (y - t) • H t)) volume) ∧
    Tendsto (fun r => ∫ t, L (fun y => φ r (y - t) • H t)) (𝓝[>] 0) (𝓝 (L H)) := by
  have hK := hH.1.isCompact.add (isCompact_closedBall (0 : Point 2) 1)
  obtain ⟨_, h⟩ := ho _ hK
  exact ⟨(eventually_exchange h hL hK hH zero_lt_one Set.Subset.rfl).mono fun _ ht => ht.1,
    tendsto_exchange h hL hK hH zero_lt_one Set.Subset.rfl⟩

end StressTensor.Bump
end
