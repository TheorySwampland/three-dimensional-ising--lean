module

public import StressTensor.Agreement.Pointwise

/-! Localization uses the actual closed supports at the lattice sites.
A fixed compact enlargement suffices for all sufficiently small meshes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

def window (H : Point 2 → Tensor) (f : Fin m → RealTest) : Set (Position m) :=
  tsupport H ×ˢ {y | ∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)}

theorem compact_window (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    IsCompact (window H f) :=
  hH.1.isCompact.prod (isCompact_pi_infinite hf)

theorem table_off_window (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    {a : ℝ} {r : Node m} (hr : locate a r ∉ window H f) : table ν z ℓ H f a r = 0 := by
  apply table_zero
  by_contra! h
  exact hr ⟨subset_tsupport H h.1, fun i => subset_tsupport (f i) (h.2 i)⟩

/-- A single physical ball works for every mesh smaller than one. -/
theorem compact_step (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    ∃ S : Set (Position m), IsCompact S ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p ∉ S, step ν z ℓ H f a p = 0 := by
  obtain ⟨R, hR⟩ := (compact_window hH hf).isBounded.exists_norm_le
  refine ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, ?_⟩
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one] with a ha ha' p hp
  apply table_off_window
  intro h
  apply hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := norm_le_norm_sub_add p (locate a (select a p))
  rw [norm_sub_rev] at he
  change a ≤ 1 at ha'
  exact he.trans ((add_le_add (locate_bound ha p) (hR _ h)).trans (by linarith only [ha']))

end StressTensor.Agreement
end
