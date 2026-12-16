module

public import UniqueCFT.Geometry.Collar.Open
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The tapered guard front consists of two circles and two
smooth radial graphs. Every residual wing has its frontier on this
front and the outer circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Narrow

variable {s r t η : ℝ} {z : ℂ}

def graph (s r t η a θ : ℝ) : ℂ :=
  circleMap 0 (s + (r-s)*(2-2*(a*(Real.cos θ-t))/η)) θ

theorem graph_cover (s r t η a : ℝ) :
    CurveCover (graph s r t η a '' Icc (-Real.pi) Real.pi) := by
  have hc : ContDiff ℝ 1 (fun θ : ℝ => s + (r-s)*(2-2*(a*(Real.cos θ-t))/η)) := by
    fun_prop
  apply CurveCover.smooth (by linarith [Real.pi_pos])
  have hd : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.add ((hd.comp hc).mul (hd.mul contDiff_const).cexp)).contDiffOn

namespace Valid
variable (h : Valid s r t η)
include h

theorem frontier_graph (hz : z ∈ frontier (base s r t η)) :
    ‖z‖ = edge s r t η z ∧ z ≠ 0 := by
  rw [h.base_open.frontier_eq] at hz
  have he := le_antisymm (h.edge_le_of_closure hz.1) (le_of_not_gt hz.2)
  exact ⟨he,norm_pos_iff.mp (h.inner.trans_le ((inner_le _ _ _ _ _).trans_eq he.symm))⟩

theorem base_curve : CurveCover (frontier (base s r t η)) := by
  apply (((CurveCover.sphere 0 s).union (CurveCover.sphere 0 r)).union
    ((graph_cover s r t η 1).union (graph_cover s r t η (-1)))).mono
  intro z hz
  obtain ⟨he,hn⟩ := h.frontier_graph hz
  have hh (a : ℝ) (ha : |dir z-t| = a * (dir z-t))
      (hg : ‖z‖ = s + (r-s)*(2-2*|dir z-t|/η)) :
      z ∈ graph s r t η a '' Icc (-Real.pi) Real.pi := by
    refine ⟨z.arg,abs_le.mp (Complex.abs_arg_le_pi _),?_⟩
    rw [graph,show Real.cos z.arg = dir z from Complex.cos_arg hn,← ha,← hg,
      circleMap_zero_norm_arg]
  unfold edge at he
  rcases max_choice s (min r (s + (r-s)*(2-2*|dir z-t|/η))) with he'|he'
  · exact .inl (.inl (by rw [mem_sphere,dist_zero_right,he,he']))
  rw [he'] at he
  rcases min_choice r (s + (r-s)*(2-2*|dir z-t|/η)) with he'|he'
  · exact .inl (.inr (by rw [mem_sphere,dist_zero_right,he,he']))
  rw [he'] at he
  rcases le_total 0 (dir z-t) with hp|hp
  · exact .inr (.inl (hh _ (by rw [one_mul,abs_of_nonneg hp]) he))
  exact .inr (.inr (hh _ (by rw [neg_one_mul,abs_of_nonpos hp]) he))

theorem wing_curve (i : Bool) : CurveCover (frontier (openWing s r t η i)) := by
  apply (h.base_curve.union (CurveCover.sphere 0 r)).mono
  intro z hz
  rw [(h.wing_open i).frontier_eq] at hz
  have hh {U : Set ℂ} (ho : IsOpen U) (hu : z ∈ U) :
      ∃ w ∈ U, w ∈ openWing s r t η i :=
    mem_closure_iff_nhds.mp hz.1 _ (ho.mem_nhds hu)
  have hn : z ∉ base s r t η := by
    intro hb
    obtain ⟨w,hw,hu⟩ := hh h.base_open hb
    exact (openWing_subset _ hu).2.1 hw
  by_cases hc : z ∈ closure (base s r t η)
  · exact .inl (by rw [h.base_open.frontier_eq]; exact ⟨hc,hn⟩)
  have hs : z ∈ closedBall (0:ℂ) r :=
    closure_ball_subset_closedBall (closure_mono
      (show openWing s r t η i ⊆ ball (0:ℂ) r from fun _ hx => hx.1) hz.1)
  rw [mem_closedBall,dist_zero_right] at hs
  rcases hs.eq_or_lt with he|he
  · exact .inr (by rw [mem_sphere,dist_zero_right,he])
  exfalso
  rcases h.outside_open he hc with hv|hv
  · obtain ⟨w,hu,hw⟩ := hh (h.wing_open true) hv
    cases i
    · exact disjoint_left.mp wings (openWing_subset _ hu) (openWing_subset _ hw)
    exact hz.2 hv
  obtain ⟨w,hu,hw⟩ := hh (h.wing_open false) hv
  cases i
  · exact hz.2 hv
  exact disjoint_left.mp wings (openWing_subset _ hw) (openWing_subset _ hu)

end Valid
end UniqueCFT.Geometry.Collar.Band
end
