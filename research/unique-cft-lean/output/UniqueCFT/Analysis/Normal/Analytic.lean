module

public import UniqueCFT.Analysis.Normal.Coefficients
public import UniqueCFT.Analysis.Normal.Radius
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity

/-! A uniformly bounded net of analytic maps between complex Banach
spaces has analytic pointwise limit on any open set. Only individual
directions converge in each Taylor coefficient. The uniform geometric
majorant justifies passing the limit through the entire series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology NNReal ENNReal

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : E} {r M : ℝ} {f : E → F} {V : Set E}
    {l : Filter J} [l.NeBot] {Q : J → E → F}

theorem analytic_limit_ball (hr : 0 < r) (hd : ∀ j, AnalyticOnNhd ℂ (Q j) (ball x r))
    (hb : ∀ j, ∀ z ∈ ball x r, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ ball x r, Tendsto (fun j => Q j z) l (𝓝 (f z))) :
    AnalyticAt ℂ f x := by
  have hM : 0 ≤ M := by
    obtain ⟨j,_⟩ := (Eventually.of_forall (f := l) fun _ => True.intro).exists
    exact (norm_nonneg _).trans (hb j x (mem_ball_self hr))
  obtain ⟨p,hp,ht⟩ := coefficient_limit hr hd hb hf
  let C := 4 * Real.exp 1 / r
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr (inv_pos.mpr hc))
  let ρ : ℝ≥0 := ⟨s,hs.le⟩
  have hρ : 0 < ρ := hs
  have h₁ : (ρ:ℝ) ≤ r := (lt_min_iff.mp hs').1.le
  have h₂ : C * ρ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ hc,one_div]
    exact (lt_min_iff.mp hs').2.le
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := radius_bound hM hc.le h₂ hp
  refine ⟨p,ρ,hrad,ENNReal.coe_pos.mpr hρ,?_⟩
  intro y hy
  have hy' : y ∈ ball (0:E) ρ := by rwa [eball_coe] at hy
  have hy₀ := mem_ball_zero_iff.mp hy'
  have hm : x+y ∈ ball x r := by
    rw [mem_ball_iff_norm,add_sub_cancel_left]
    exact hy₀.trans_le h₁
  have hsm := (summable_geometric_of_lt_one
    (show 0 ≤ C*‖y‖ by positivity) ((mul_lt_mul_of_pos_left hy₀ hc).trans_le h₂)).mul_right M
  have hbound (j : J) (n : ℕ) :
      ‖coefficients (Q j) x n (fun _ => y)‖ ≤ (C*‖y‖)^n*M := by
    refine ((coefficients (Q j) x n).le_of_opNorm_le
      (coefficient_bound hr (hd j) (hb j) n) _).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,mul_right_comm]
  have hu : Tendsto (fun j => (coefficients (Q j) x).sum y) l (𝓝 (p.sum y)) :=
    tendsto_tsum_of_dominated_convergence
      (f := fun j n => coefficients (Q j) x n (fun _ => y)) hsm
      (fun n => ht n (fun _ => y)) (.of_forall hbound)
  have he : p.sum y = f (x+y) := tendsto_nhds_unique
    (hu.congr fun j => coefficient_sum hr (hd j) hρ h₁
      (radius_bound hM hc.le h₂ (coefficient_bound hr (hd j) (hb j))) hy')
    (hf _ hm)
  rw [← he]
  exact p.hasSum (eball_subset_eball hrad hy)

theorem analytic_limit (ho : IsOpen V) (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V)
    (hb : ∀ j, ∀ z ∈ V, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ V, Tendsto (fun j => Q j z) l (𝓝 (f z))) :
    AnalyticOnNhd ℂ f V := by
  intro z hz
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho z hz
  exact analytic_limit_ball hr (fun j => (hd j).mono hs) (fun j _ hy => hb j _ (hs hy))
    (fun _ hy => hf _ (hs hy))

end UniqueCFT.NormalFamily
end
