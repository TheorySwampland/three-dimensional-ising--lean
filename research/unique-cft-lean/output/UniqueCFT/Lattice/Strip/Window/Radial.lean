module

public import UniqueCFT.Lattice.Strip.Window.KernelGerm
public import UniqueCFT.Lattice.Strip.Window.OddsRadial

/-! For a fixed mesh realization, the four endpoint germ limits on
rectifiable radial cuts suffice. In particular there is no conditional
mixing input to the limiting sampling argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Coupling

namespace Likelihood

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : UniqueCFT.Transfer.Realization ν p a μ}
    {ω : ℕ → Circle × ℂ} {S E F : ℕ → Finset PlaneSite}

theorem RadialCuts.along (h : RadialCuts a ω S E F (Traced r)) :
    AlongCuts ν (law μ) (sample r) a ω S E F := by
  obtain ⟨D, γ, u, v, hD, hγ, hcuts⟩ := h
  refine ⟨D, γ, u, v, hD, hγ, ?_⟩
  intro δ hδ hsmall
  obtain ⟨L, R, B, ⟨g⟩, hu, hl, hr, hv, hb⟩ := hcuts δ hδ hsmall
  exact ⟨L, R, B, four_of_germs g hu hl hr hv, hb⟩

theorem RadialCuts.bounds (h : RadialCuts a ω S E F (Traced r)) :
    ∃ C : ℝ, 1 ≤ C ∧ Bounded (planeLaw ν) S F C := by
  obtain ⟨D, _, _, _, hD, _, hcuts⟩ := h
  obtain ⟨L, R, _, ⟨g⟩, _⟩ := hcuts D hD le_rfl
  have h₁ (n) : S n ⊆ S n ∪ L n := Finset.subset_union_left
  have h₂ (n) : F n ⊆ R n ∪ F n := Finset.subset_union_right
  obtain ⟨c, _⟩ := r.sensors (restrict_gap g h₁ h₂)
  exact eventual_ratio_bounds ν c

/-- The conditional density has a strictly positive limiting sample
on some further subsequence of each given mesh sequence. -/
theorem RadialCuts.ratio (h : RadialCuts a ω S E F (Traced r)) :
    AlongRatio ν (law μ) (sample r) S E F := by
  obtain ⟨C, hC, hb⟩ := h.bounds
  exact h.along.ratio_limit (sample_law r) r.limit.1.2 (.of_forall r.limit.1.1)
    (zero_lt_one.trans_le hC) hb

end Likelihood

end UniqueCFT.StripWindow
end
