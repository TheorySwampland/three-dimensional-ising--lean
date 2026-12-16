module

public import UniqueCFT.Model.Report.PolymerInput
public import UniqueCFT.Lattice.Report.Speed.Action

/-! The compact lifted state space transfers approximation by physical
inputs to the stronger norm. The proof excludes the compact complement
of any strong ball at the given point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open Set Metric QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {r : ℝ} [Fact (1 < r)]

set_option synthInstance.maxHeartbeats 100000

theorem accessible (D : Radial.Step P n w a) (B : Radial.BlockMap P n w a D.slot D.parameter)
    (ho : Odd n) {hr : w.value < r} {K : Set (RealSpace P.menu.A r)} (hk : IsCompact K)
    (hcover : P.states w a ⊆ embedding a w hr '' K) {x : RealSpace P.menu.A r}
    (hx : embedding a w hr x ∈ B.domain) : Accessible D hr x := by
  intro ε hε
  by_contra h
  let S := K ∩ (ball x ε)ᶜ
  have hc : IsCompact S := hk.inter_right isOpen_ball.isClosed_compl
  have hu : embedding a w hr x ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  have hu' : embedding a w hr x ∈ embedding a w hr '' S := by
    refine closure_minimal ?_ (hc.image (embedding a w hr).continuous).isClosed hu
    rintro _ ⟨d,W,Y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := hcover (W.mem_states w a)
    refine ⟨z,⟨hz,?_⟩,he⟩
    exact fun hd => h ⟨d,⟨W,Y,hy,ho⟩,z,he,mem_ball.mp hd⟩
  obtain ⟨z,hz,he⟩ := hu'
  have hzx := embedding_injective a w hr he
  exact hz.2 (hzx.symm ▸ mem_ball_self hε)

end UniqueCFT.Report.Polymer.RealSpace
end
