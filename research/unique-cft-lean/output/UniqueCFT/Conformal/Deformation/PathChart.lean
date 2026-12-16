module

public import UniqueCFT.Conformal.Deformation.PathBounds
public import UniqueCFT.Conformal.Deformation.PathStage
public import UniqueCFT.Conformal.Deformation.PhysicalInput
public import UniqueCFT.Conformal.Deformation.StageBoundGrid
public import UniqueCFT.Conformal.Deformation.InputStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One physical step on a local chart. Restriction to a chart and
restriction to a visible mask commute, so the common observation space
can be used for the entire path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {K : CorrelationKernel} (hg : G.ChartBounds) (q : PathParameter ν K s.δ)

set_option maxHeartbeats 800000 in
theorem chartStep
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 1 / 2 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < s.δ) (hδ' : s.δ < 1)
    (hm : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold q.k)
    (c : G.CellIndex) (S : Finset G.CellIndex) (a b : Fin 5)
    (t : ℕ) (ht : t < G.chartSize q.k) :
    hg.ChartStep q.eight hm c S a b t q.cost := by
  obtain ⟨z, _, _, hstep⟩ := hg.chartStage_step q.eight hm c a b ht
  let X := hg.chartPath q.eight hm c a b
  let x₀ := G.centerAt c + G.chartScale c • patchCenter (2 * q.k * G.M) z
  let w := G.chartWidth c / q.k
  let D := (gridMask G.N G.M G.K).region S
  have hu := hg.chartStage_bound q.eight hm hlo (by linarith) c a b t w x₀
  have hu' := (hu.with_regular (hg.chartStage_const q.eight hm c 0)).indicator D
  have hwidth := G.chartWidth_pos c
  have hk : 1 ≤ (q.k : ℝ) := by exact_mod_cast q.k_pos
  have hr : w ≤ G.chartWidth c := div_le_self hwidth.le hk
  have hw : w / G.chartWidth c = 1 / (q.k : ℝ) := by
    have hk' := zero_lt_one.trans_le hk
    unfold w
    field_simp
  have hd := local_doseBound hg hlo (by linarith) c w x₀
  have hd' : DoseBound (G.chartWidth c) Δ ((G.chartWindow c).indicator (G.maskDose S)) w x₀ := by
    have he : (G.chartWindow c).indicator (G.maskDose S) =
        D.indicator ((G.chartWindow c).indicator G.dose) := by
      change (G.chartWindow c).indicator (D.indicator G.dose) = _
      rw [Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm]
    rw [he]
    exact hd.indicator D
  have hcost := G.chartStage_cost q.eight c (G.chartParameter c a) (G.chartParameter c b)
  rw [radius_sub_comm] at hcost
  unfold ChartStep
  simp_rw [← hg.chartInput_linear c S]
  refine X.step_of_stage (G := G) (hg.chartFamily c) q ht (hg.chartInput c S)
    hs hK (by linarith) hhi hδ hδ' hstep hstep.zero_input le_rfl hr hw hu hu'
    (measurableSet_cellWindow G.N G.M c) rfl G.compactDose.measurable (G.measurable_maskDose S)
    hd hd' (fun _ _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
    (hg.chartInput_ae c S) ?_ ?_ (hg.chartInput_covers c S) hcost ?_
  · exact fun n _ hx _ => hg.chartStage_covers q.eight hm c a b t n hx
  · exact fun n _ hx _ => hg.chartStage_covers q.eight hm c a b (t + 1) n hx
  · exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
