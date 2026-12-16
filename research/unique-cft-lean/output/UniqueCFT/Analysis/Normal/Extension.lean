module

public import UniqueCFT.Analysis.Normal.Form
public import UniqueCFT.Analysis.Normal.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local complexification of a real analytic scalar function pulled
back along a continuous real projection. The extension agrees exactly
on the real slice through its base point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric Complex
open scoped Topology ENNReal NNReal

variable {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π : E →L[ℝ] X)

theorem extend_series (p : FormalMultilinearSeries ℝ X ℝ) (hp : 0 < p.radius) :
    ∃ q : FormalMultilinearSeries ℂ E ℂ, 0 < q.radius ∧
      ∀ v : E, π (I • v) = 0 → ∀ n, q n (fun _ => v) = p n (fun _ => π v) := by
  choose L hL hval using extend_form π
  let q : FormalMultilinearSeries ℂ E ℂ := fun n => L n (p n)
  refine ⟨q,?_,fun v hv n => hval n (p n) (fun _ => v) (fun _ => hv)⟩
  obtain ⟨M,c,hM,hc,hb⟩ := p.le_mul_pow_of_radius_pos hp
  let C := 1 + 2*‖π‖*c
  have hC : 0 < C := by unfold C; positivity
  let ρ : ℝ≥0 := ⟨C⁻¹,(inv_pos.mpr hC).le⟩
  have hρ : 0 < ρ := inv_pos.mpr hC
  have hs : C*(ρ:ℝ) ≤ 1 := (mul_inv_cancel₀ hC.ne').le
  apply (ENNReal.coe_pos.mpr hρ).trans_le
  refine radius_bound hM.le hC.le hs ?_
  intro n
  have h₁ : 0 ≤ 2*‖π‖*c := by positivity
  have h₂ : 2*‖π‖*c ≤ C := le_add_of_nonneg_left zero_le_one
  refine ((L n).le_opNorm (p n)).trans ((mul_le_mul (hL n) (hb n)
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_left_comm,← mul_pow,mul_comm M]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ _) hM.le

theorem complex_extension (z : E) {R : X → ℝ} (h : AnalyticAt ℝ R (π z)) :
    ∃ V ∈ 𝓝 z, ∃ F : E → ℂ, AnalyticOnNhd ℂ F V ∧
      ∀ w ∈ V, π (I • (w-z)) = 0 → F w = R (π w) := by
  obtain ⟨p,r,hp⟩ := h
  obtain ⟨q,hq,he⟩ := extend_series π p (hp.r_pos.trans_le hp.r_le)
  let V := {w : E | w-z ∈ eball 0 q.radius ∧ π (w-z) ∈ eball 0 r}
  have ht : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
    simpa only [id_eq,sub_self] using ((tendsto_id (α := E) (x := 𝓝 z)).sub_const z)
  have ht' : Tendsto (fun w => π (w-z)) (𝓝 z) (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using (π.continuous.tendsto _).comp ht
  have hv : V ∈ 𝓝 z := by
    filter_upwards [ht.eventually (eball_mem_nhds _ hq),
      ht'.eventually (eball_mem_nhds _ hp.r_pos)] with w h₁ h₂
    exact ⟨h₁,h₂⟩
  refine ⟨V,hv,fun w => q.sum (w-z),?_,?_⟩
  · intro w hw
    exact ((q.hasFPowerSeriesOnBall hq).analyticOnNhd _ hw.1).fun_comp (f := fun x => x-z)
      (analyticAt_id.sub analyticAt_const)
  intro w hw hi
  have hs := hp.hasSum hw.2
  rw [show π z + π (w-z) = π w by rw [map_sub,add_sub_cancel]] at hs
  exact (q.hasSum hw.1).unique ((hasSum_ofReal.mpr hs).congr_fun
    fun n => he _ hi n)

end UniqueCFT.NormalFamily
end
