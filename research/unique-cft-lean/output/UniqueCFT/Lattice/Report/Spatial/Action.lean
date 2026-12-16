module

public import UniqueCFT.Lattice.Report.Spatial.Motion

/-! Finite spatial symmetry actions preserving the unit cube and the
critical Ising measure. The action includes central inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Mixing

structure Action (G : Type) [Group G] [Fintype G] where
  motion : G → Motion
  mul : ∀ a b x, (motion (a*b)).rigid.motion x =
    (motion a).rigid.motion ((motion b).rigid.motion x)
  one : ∀ x, (motion 1).rigid.motion x = x
  inv : ∃ a, motion a = inversion
  norm : ∀ a x, ‖(motion a).rigid.motion x‖ = ‖x‖
  spin : ∀ (ν : CriticalState) (a : G) {S : Finset Site} {F : SpinConfiguration → ℝ},
    SpinLocal S F →
    (∫ σ, F (fun i => σ ((motion a).site i)) ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure

end UniqueCFT.Report.Spatial
end
