module

public import UniqueCFT.Analysis.Rigidity.Velocity.Points
public import UniqueCFT.Analysis.Rigidity.Velocity.Simultaneous
public import UniqueCFT.Analysis.Rigidity.Curve.Existence

/-! Simultaneous first-order control on an arbitrary fixed finite
configuration. The radius and speed constant may depend on the
number of points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Filter
open scoped Topology RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {F : E → ℝ}

theorem fixed_points (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∀ᶠ p in 𝓝 (0:ι → E), ∃ V : ι → E,
      (∀ i, ‖V i‖ ≤ C*‖p i‖ ∧ ⟪p i,V i⟫ ≤ -‖p i‖^2 ∧ fderiv ℝ F (p i) (V i) ≤ 0) ∧
      ∀ i j, ⟪p i-p j,V i-V j⟫ ≤ -‖p i-p j‖^2 ∧ ‖V i-V j‖ ≤ C*‖p i-p j‖ :=
  points (simultaneous (sign_select ((ι → E) × ℝ))) hF hz hn

end UniqueCFT.Rigidity.Velocity
end
