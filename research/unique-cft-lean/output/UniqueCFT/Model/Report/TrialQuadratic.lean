module

public import UniqueCFT.Lattice.Report.Polymer.Cluster
public import UniqueCFT.Lattice.Report.Polymer.Rotation
public import UniqueCFT.Analysis.Normal.Estimate
public import UniqueCFT.Model.Report.TrialSegment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring

/-! Quadratic errors of the complex trial after real restriction
and of the physical log-ratio trial along a fixed real segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open Filter Set Metric QFTModel.Ising3D
open scoped Topology Classical

variable {A : Type} {r s C δ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x y : RealSpace A r} {Q : Space A r → Space A s}

theorem trial_quadratic (h : r ≤ s) (hδ : 0 < δ)
    (hd : AnalyticOnNhd ℂ Q (ball (embed x) δ))
    (hb : ∀ z ∈ ball (embed x) δ, ‖Q z‖ ≤ C) (hy : y ∈ ball x δ) :
    ‖trial h Q y - trial h Q x - fderiv ℝ (trial h Q) x (y-x)‖ ≤
      (4*C/δ^2)*‖y-x‖^2 := by
  let F := Space.restrict h ∘ Q
  have hF : AnalyticOnNhd ℂ F (ball (embed x) δ) := (Space.restrict h).comp_analyticOnNhd hd
  have hk (z) (hz : z ∈ ball (embed x) δ) : ‖F z‖ ≤ C :=
    (Space.norm_restrict h (Q z)).trans (hb z hz)
  have hh : embed y ∈ ball (embed x) δ := by
    rwa [mem_ball_iff_norm,← map_sub,norm_embed,← mem_ball_iff_norm]
  have he := NormalFamily.quadratic hδ hF.differentiableOn hk hh
  rw [← map_sub,norm_embed] at he
  change ‖re (F (embed y)) - re (F (embed x)) -
    fderiv ℝ (re ∘ F ∘ embed) x (y-x)‖ ≤ _
  rw [NormalFamily.real_derivative embed re (hF _ (mem_ball_self hδ)).differentiableAt,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_sub,← map_sub]
  exact (norm_re_le _).trans he

theorem trial_direction (h : r ≤ s) (hδ : 0 < δ)
    (hd : AnalyticOnNhd ℂ Q (ball (embed x) δ))
    (hb : ∀ z ∈ ball (embed x) δ, ‖Q z‖ ≤ C)
    (b : Site → A) (v : RealSpace A r) {t : ℝ} (hy : x + t • v ∈ ball x δ) :
    |read r b (trial h Q (x + t • v)) - read r b (trial h Q x) -
      t * read r b (fderiv ℝ (trial h Q) x v)| ≤ (4*C/δ^2*‖v‖^2)*t^2 := by
  have he := trial_quadratic h hδ hd hb hy
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  rw [← smul_eq_mul,← map_smul,← map_sub,← map_sub,← Real.norm_eq_abs]
  exact (read_le _ _).trans (he.trans_eq (by ring))

end UniqueCFT.Report.Polymer.RealSpace

namespace UniqueCFT.FirstOrder

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

theorem compact_ray (x v : E) : IsCompact (segment ℝ x (x+v)) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

theorem ray {f : E → ℝ} {C t : ℝ} (h : FirstOrder f (segment ℝ x (x+v)) C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |f (x+t • v)-f x-t*fderiv ℝ f x v| ≤ C * ‖v‖^2*t^2 := by
  have hm : x + t • v ∈ segment ℝ x (x+v) := by
    rw [segment_eq_image']
    exact ⟨t,ht,by rw [add_sub_cancel_left]⟩
  have he := h.error x (left_mem_segment ..) _ hm
  rw [dist_eq_norm,add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs] at he
  exact he.trans_eq (by ring)

end UniqueCFT.FirstOrder

namespace UniqueCFT.Report.Radial.Step

open Filter Set Metric QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

theorem trial_direction (x v : Space P.menu.A) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ b, ∀ t ∈ Icc (0:ℝ) 1,
      |D.trial (8*j) b (x + t • v) - D.trial (8*j) b x -
        t * fderiv ℝ (D.trial (8*j) b) x v| ≤ C * (8*(j:ℝ)+2)^6*t^2 := by
  obtain ⟨B,_,h⟩ := D.growth_on (FirstOrder.compact_ray x v) (convex_segment _ _)
  refine ⟨B*‖v‖^2,fun j b t ht => ?_⟩
  have he := (h (8*j) b).ray ht
  push_cast at he
  exact he.trans_eq (by ring)

end UniqueCFT.Report.Radial.Step
end
