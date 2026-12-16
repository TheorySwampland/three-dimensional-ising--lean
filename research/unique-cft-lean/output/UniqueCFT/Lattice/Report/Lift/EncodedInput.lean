module

public import UniqueCFT.Lattice.Report.Lift.Sound
public import UniqueCFT.Lattice.Report.Speed.Closed

/-! Every eligible field kernel is approached by genuine input
states of the prescribed step. No fixed-point condition is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Sound

open QFTModel.Ising3D Radial Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {K : Kernel P.menu.A} {good : ℕ → Prop} {Δ : ℝ}

theorem encoded_input (h : Sound D μ Δ good) (hk : Eligible P D.slot μ K) :
    encoded P μ K w a ∈ D.inputs := by
  obtain ⟨s,W,_,_,hm,hb⟩ := h.inputs hk hk
  apply (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto
    (hm.left.mixed.tendsto_radial w a)
  filter_upwards with j
  obtain ⟨Y,hy⟩ := h.advance (hb j).1 (hb j).2 (W j)
  exact subset_closure ⟨s j,W j,Y,hy,rfl⟩

end UniqueCFT.Report.Lift.Sound
end
