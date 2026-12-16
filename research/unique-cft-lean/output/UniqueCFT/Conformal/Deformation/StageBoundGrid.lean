module

public import UniqueCFT.Conformal.Deformation.StageBound
public import UniqueCFT.Conformal.Deformation.StageGrid
public import UniqueCFT.Conformal.Deformation.DoseRange
import UniqueCFT.Observation.MaskSpaceJoint
import Mathlib.Tactic.Linarith

/-!
# Exterior bounds on the aligned observation grid

For the global path the refined 64-cell neighborhood stays within
the controlled part of the original layer. In a recentered chart the
measure itself is restricted to the chart window, so the original
dose can be used unchanged. Both constructions include the initial
observation with constant zero cutoff.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {k : ℕ} {b c : Point 2} {j : Position}

/-- A global stage on the full physical observation domain. -/
theorem fullStage_bound (hk : 128 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hc : ‖c‖ ≤ 2 * s.h)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 3 / 2) (hj : j ∈ grid (k * G.N) G.K) (t : ℕ) :
    StageBound volume (3 * s.L) (Tiling.width G.N j.1) (Tiling.width (k * G.N) j.1)
      Δ 0 b c (patchCenter (k * G.N) j) (G.fullStage k t) G.dose := by
  refine ⟨G.fullStage_regular (by omega) hs hb hc t, ?_, ?_⟩
  · exact Eventually.of_forall fun x hx =>
      (G.dose_radius hx).trans (by linarith only [s.L_pos])
  · apply Eventually.of_forall
    intro x hx
    obtain ⟨h₀, h₁⟩ := layerDose_on_patch64 G.N_pos hk hlo hhi hj hx
    exact (abs_of_nonneg h₀).le.trans h₁

/-- Input path in the original global frame. -/
theorem fullInput_bound (hk : 128 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 3 / 2)
    (hj : j ∈ grid (k * G.N) G.K) :
    StageBound volume (3 * s.L) (Tiling.width G.N j.1) (Tiling.width (k * G.N) j.1)
      Δ 0 b 0 (patchCenter (k * G.N) j) 0 G.dose := by
  have hz : ‖(0 : Point 2)‖ ≤ 2 * s.h := by rw [norm_zero]; exact mul_nonneg zero_le_two s.hh.le
  have he : G.fullStage k 0 = 0 := funext fun _ => stage_zero _ _ _ _ _
  rw [← he]
  exact G.fullStage_bound hk hs hb hz hlo hhi hj 0

namespace ChartBounds

variable {G} (hg : G.ChartBounds)

include hg in
private theorem chart_bound_of_regular (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 3 / 2)
    (q : G.CellIndex) (w : ℝ) (x₀ : Point 2) {φ : Point 2 → ℝ}
    (hreg : RegularStage (3 * G.chartScale q) (G.centerAt q) b c φ) :
    StageBound (volume.restrict (G.chartWindow q)) (3 * G.chartScale q) (G.chartWidth q) w
      Δ (G.centerAt q) b c x₀ φ G.dose := by
  have hm : MeasurableSet (G.chartWindow q) := measurableSet_cellWindow _ _ _
  have ha := ae_restrict_mem (μ := volume) hm
  refine ⟨hreg, ?_, ?_⟩
  · exact ha.mono fun _ hx _ =>
      (G.chartWindow_radius q hx).trans (by linarith only [G.chartScale_pos q])
  · filter_upwards [ha] with x hx
    intro _
    have hu := local_doseBound hg hlo hhi q 0 x x (by simp)
    rwa [Set.indicator_of_mem hx] at hu

include hg in
/-- Recentered stages use the same dose at every stage. -/
theorem chartStage_bound (hk : 8 ≤ k)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 3 / 2)
    (q : G.CellIndex) (i j : Fin 5) (t : ℕ) (w : ℝ) (x₀ : Point 2) :
    StageBound (volume.restrict (G.chartWindow q)) (3 * G.chartScale q) (G.chartWidth q) w
      Δ (G.centerAt q) (G.chartParameter q i) (G.chartParameter q j) x₀
        (G.chartStage k q t) G.dose :=
  hg.chart_bound_of_regular hlo hhi q w x₀ (hg.chartStage_regular hk hs q i j t)

include hg in
/-- Input map in the recentered chart. The parameter is independent of
the two model parameters used in the same exterior experiment. -/
theorem chartInput_bound (hk : 8 ≤ k)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 3 / 2)
    (q : G.CellIndex) (w : ℝ) (x₀ : Point 2) :
    StageBound (volume.restrict (G.chartWindow q)) (3 * G.chartScale q) (G.chartWidth q) w
      Δ (G.centerAt q) b 0 x₀ 0 G.dose := by
  apply hg.chart_bound_of_regular hlo hhi q w x₀
  have hz : ‖(0 : Point 2)‖ ≤ 2 * s.h := by rw [norm_zero]; exact mul_nonneg zero_le_two s.hh.le
  have hN := (show 8 ≤ 2 * k by omega).trans (Nat.le_mul_of_pos_right _ G.M_pos)
  have hu := regularStage (K := 0) hN (G.chartScale_pos q) s.hh.le (G.centerAt q)
    0 hb hz (G.chartStage_small hk q hs)
  have he : G.chartStage k q 0 = 0 := funext fun _ => stage_zero _ _ _ _ _
  rw [pow_zero, mul_one] at hu
  rw [← he]
  exact hu

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
