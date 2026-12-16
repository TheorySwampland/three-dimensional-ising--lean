module

public import UniqueCFT.Lattice.Report.Polymer.Extension
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a common complex ball, every finite trial log weight extends
holomorphically with variation controlled by the volume. The first term
is the complexification of a radial linear functional and the remaining
summands belong to one finite family of analytic log likelihoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Filter Set Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open Radial (Weight Step score score_dist)
open Radial.Step (input table)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {r : ℝ} [Fact (1 < r)] {w : Weight} {n : ℕ} {a : P.menu.A}
    (hw : w.value < r) (D : Radial.Step P n w a) (x : RealSpace P.menu.A r)

private theorem finite_lip {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Finite ι] [Finite κ] {F : ι → κ → E → ℂ} {v : E}
    (h : ∀ i k, AnalyticAt ℂ (F i k) v) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝 v, ∀ i k, ‖F i k u - F i k v‖ ≤ C * dist u v := by
  choose B hB hb using fun i k => (h i k).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨C,hC⟩ := (finite_range (fun z : ι × κ => B z.1 z.2)).bddAbove
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  filter_upwards [(hb i k).bound] with u hu
  rw [dist_eq_norm]
  exact hu.trans (mul_le_mul_of_nonneg_right
    ((hC (mem_range_self (i,k))).trans (le_max_right _ _)) (norm_nonneg _))

set_option synthInstance.maxHeartbeats 100000 in
private theorem score_extension {S : Finset Site} (z : ↥S → P.menu.A) :
    ∃ L : Space P.menu.A r →L[ℂ] ℂ,
      (∀ y, L (embed y) = (score w (fun _ => a) z (fun _ => a) (embedding a w hw y) : ℂ)) ∧
      ‖L‖ ≤ (S.card : ℝ) * (4*w.cost*‖project a w hw‖) := by
  let f := score w (fun _ => a) z (fun _ => a)
  let g := Complex.ofRealCLM.comp (f.comp (project a w hw))
  refine ⟨NormalFamily.complexPart g,?_,?_⟩
  · intro y
    simp only [NormalFamily.complexPart_apply,g,ContinuousLinearMap.comp_apply,
      project_embed,project_I,map_zero,smul_zero,sub_zero]
    rfl
  have hp := w.cost_pos
  have hg : ‖g‖ ≤ (S.card : ℝ) * (2*w.cost*‖project a w hw‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖(f (project a w hw u) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    have hh := score_dist w (fun _ => a) z (fun _ => a) (project a w hw u) 0
    rw [map_zero,dist_zero_right,dist_zero_right] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((project a w hw).le_opNorm u) (by positivity : 0 ≤ 2*w.cost))
      (Nat.cast_nonneg _)).trans_eq (by ring))
  exact (NormalFamily.complexPart_norm g).trans
    ((mul_le_mul_of_nonneg_left hg zero_le_two).trans_eq (by ring))

private theorem sizes (n j : ℕ) :
    ((input n (8*j)).card : ℝ) ≤ (16*n+1:ℝ)^3 * (j+2:ℝ)^3 ∧
    ((box (8*j)).card : ℝ) ≤ 16^3 * (j+2:ℝ)^3 := by
  constructor
  · refine (box_card_cast (n*(8*j+2))).le.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) n]
  · refine (box_card_cast (8*j)).le.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith

set_option synthInstance.maxHeartbeats 100000 in
theorem trial_weight :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ j : ℕ, ∀ b : Site → P.menu.A,
      ∀ z : ↥(input n (8*j)) → P.menu.A, ∃ F : Space P.menu.A r → ℂ,
        AnalyticOnNhd ℂ F (ball (embed x) δ) ∧
        (∀ y ∈ ball x δ, F (embed y) = D.logWeight (8*j) b z (embedding a w hw y)) ∧
        ∀ u ∈ ball (embed x) δ,
          ‖F u - F (embed x)‖ ≤ C * (j+2:ℝ)^3 * dist u (embed x) := by
  obtain ⟨d,hd,G,ha,he⟩ := common_extension hw D x
  obtain ⟨B,hB,hb⟩ := finite_lip (F := G) (v := embed x)
    (fun i k => ha i k _ (mem_ball_self hd))
  obtain ⟨e,he₀,hg⟩ := Metric.mem_nhds_iff.mp hb
  let δ := min d e
  have hδ : 0 < δ := lt_min hd he₀
  have hd' : δ ≤ d := min_le_left _ _
  have hs := fun {u} (hu : u ∈ ball (embed x) δ) =>
    hg (ball_subset_ball (min_le_right d e) hu)
  let M := 4*w.cost*‖project a w hw‖
  have hp := w.cost_pos
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨δ,hδ,(16*n+1:ℝ)^3 * M + 16^3 * B,by positivity,?_⟩
  intro j b z
  obtain ⟨L,hL,hN⟩ := score_extension (a := a) hw z
  let f := fun i : Site => G (table (a := a) n (8*j) z i) (b i)
  refine ⟨fun u => L u + ∑ i ∈ box (8*j), f i u,?_,?_,?_⟩
  · intro u hu
    exact (L.analyticAt _).add
      (Finset.analyticAt_fun_sum _ fun i _ => ha _ _ _ (ball_subset_ball hd' hu))
  · intro y hy
    change L (embed y) + (∑ i ∈ box (8*j), f i (embed y)) = _
    rw [hL,Step.logWeight,Complex.ofReal_add,Complex.ofReal_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      he y (ball_subset_ball hd' hy) _ _)
  intro u hu
  have hd₀ := dist_nonneg (x := u) (y := embed x)
  have hl : ‖L u - L (embed x)‖ ≤
      (16*n+1:ℝ)^3 * (j+2:ℝ)^3 * M * dist u (embed x) := by
    rw [← map_sub,dist_eq_norm]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hN.trans
      (mul_le_mul_of_nonneg_right (sizes n j).1 hm)) (norm_nonneg _))
  have hf : ‖∑ i ∈ box (8*j), (f i u - f i (embed x))‖ ≤
      16^3 * (j+2:ℝ)^3 * (B * dist u (embed x)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => show ‖f i u - f i (embed x)‖ ≤ B * dist u (embed x) from
        hs hu _ _)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sizes n j).2 (mul_nonneg hB.le hd₀)
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  exact (norm_add_le _ _).trans ((add_le_add hl hf).trans_eq (by ring))

end UniqueCFT.Report.Polymer.RealSpace
end
