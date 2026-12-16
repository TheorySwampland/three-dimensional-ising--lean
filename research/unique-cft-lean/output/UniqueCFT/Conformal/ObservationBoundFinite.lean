module

public import UniqueCFT.Conformal.ObservationBoundChartRead
public import UniqueCFT.Conformal.ObservationBoundDensityShift
public import UniqueCFT.Observation.Entropy.ExtensionMask

/-! Transferring local readout and screening estimates across a finite
parameter extension. No parameter outside the original finite list enters
the log contrasts, spatial localization, or screening error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {B B' C J : ℝ}

/-- Tests in the small Euclidean ball are in the interior of the core
also for the sup norm used to cut the spatial windows. -/
theorem inside_half (hf : ∀ y ∈ tsupport (f : Point 2 → ℝ), sqLength y < (1/8 : ℝ)^2) :
    ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2 := by
  intro x hx
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (coord_sq_le _ _).trans ((hf x (subset_tsupport (f : Point 2 → ℝ) hx)).le.trans
    (by norm_num))

namespace AlignedGrid.Report

variable {e : G.Report} {D E : e.Logs}

theorem ShiftBound.mono {j : Fin 3} (h : e.ShiftBound j B) (hb : B ≤ B') :
    e.ShiftBound j B' := by
  apply LimL2Bound.mono h
  have := s.N_pos
  have := s.L_pos
  have := s.hh
  gcongr

theorem screening_of_agreement
    (ha : ∀ n, MaskedLog.Agreement (D n) (E n) (timeParameter s.h))
    {b : Point 2} (hb : b = timeParameter s.h ∨ b = -timeParameter s.h)
    (hs : MaskedLog.Screening s atTop e.sampleMeasure D b J) :
    MaskedLog.Screening s atTop e.sampleMeasure E b J := by
  intro c hc S hS
  have he n := (ha n).screeningError_eq hb c ((gridMask G.N G.M G.K).region S)
  simp_rw [← he]
  exact hs c hc S hS

end AlignedGrid.Report

namespace AlignedGrid.ChartBounds

variable {I : Type} [Finite I] {F : SpatialFamily (volume : Measure (Point 2)) I}
    {hg : G.ChartBounds} {D : (hg.jointReport F).Logs}

theorem readsLocal_of_agreement
    (ha : ∀ n, MaskedLog.Agreement (hg.logs F n) (D n) (timeParameter s.h))
    (n : ℕ) (c : G.CellIndex) (hc : c.val ∉ frozen G.N G.M G.K) :
    (hg.jointReport F).ReadsLocal D hg n c (hg.localInclusion F n c) := by
  unfold Report.ReadsLocal
  rw [← (ha n).contrast_eq]
  exact hg.readsLocal F n c hc

end AlignedGrid.ChartBounds

/-- A single coefficient for the finite difference and the two kinds of
replacement. The factor 15 is the cost of the finite Hölder extension. -/
def finiteLikelihoodCost (C B J δ : ℝ) : ℝ :=
  max B (max (15 * C) (max (4 * (15 * C) * 3 ^ (1 - δ)) (2 * J)))

theorem finiteLikelihoodCost_bounds (C B J δ : ℝ) :
    B ≤ finiteLikelihoodCost C B J δ ∧ 15 * C ≤ finiteLikelihoodCost C B J δ ∧
    4 * (15 * C) * 3 ^ (1 - δ) ≤ finiteLikelihoodCost C B J δ ∧
    2 * J ≤ finiteLikelihoodCost C B J δ := by
  unfold finiteLikelihoodCost
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end UniqueCFT.Observation.Spin
end
