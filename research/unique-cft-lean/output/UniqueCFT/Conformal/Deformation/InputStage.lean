module

public import UniqueCFT.Conformal.Deformation.InputStep
public import UniqueCFT.Conformal.Deformation.StageBound

/-!
The true signal is fixed while the model is deformed. Retain the
geometric support and dose of a stage when changing its regular map.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Deformation

theorem Deformation.StageBound.with_regular {ρ : Measure (Point 2)} {Q r w Δ : ℝ}
    {z b c x₀ b' c' : Point 2} {φ ψ dose : Point 2 → ℝ}
    (u : StageBound ρ Q r w Δ z b c x₀ φ dose) (h : RegularStage Q z b' c' ψ) :
    StageBound ρ Q r w Δ z b' c' x₀ ψ dose :=
  ⟨h, u.support, u.dose⟩

namespace Spin.AlignedGrid

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {k : ℕ}

theorem fullStage_const (G : AlignedGrid ν p μ Δ f s) (hk : 8 ≤ k)
    (hs : s.N * s.L * s.h < refinementThreshold k) {a : Point 2} (ha : ‖a‖ ≤ 2 * s.h) :
    RegularStage (3 * s.L) 0 a a 0 :=
  (G.fullStage_regular hk hs ha ha 0).constant

theorem ChartBounds.chartStage_const {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds)
    (hk : 8 ≤ k) (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (c : G.CellIndex) (i : Fin 5) :
    RegularStage (3 * G.chartScale c) (G.centerAt c)
      (G.chartParameter c i) (G.chartParameter c i) 0 :=
  (hg.chartStage_regular hk hs c i i 0).constant

end Spin.AlignedGrid
end UniqueCFT.Observation
end
