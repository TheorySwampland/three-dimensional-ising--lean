module

public import UniqueCFT.Lattice.Planar.Mixed.Distance
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-! On a moved interface, displacement is exactly the prescribed
distance. A nearest original point belongs to both old closures, even
when the new distance vanishes at the edge of the support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Metric

variable {U W V : Set ℂ} {x p q : ℂ} {l : ℝ} {c : ℂ → ℝ}

theorem at_level (h : PlanePartition U W V) (hc : Continuous c) (hp : ∀ z, 0 ≤ c z)
    (hx : x ∈ closure (grow U V c) ∩ closure (rest U V c)) :
    infDist x U = c x ∧ x ∈ closure V ∧ x ∉ grow U V c := by
  have h₁ : closure (grow U V c) ⊆ {z | infDist z U ≤ c z} := by
    refine closure_minimal ?_ (isClosed_le (continuous_infDist_pt U) hc)
    rintro z (hz|hz)
    · exact (infDist_zero_of_mem hz).trans_le (hp z)
    exact hz.2.le
  have h₂ : closure (rest U V c) ⊆ {z | c z ≤ infDist z U} :=
    closure_minimal (fun _ hz => hz.2.le) (isClosed_le hc (continuous_infDist_pt U))
  have hv : x ∈ closure V := closure_mono (show rest U V c ⊆ V from fun _ hz => hz.1) hx.2
  have hu : closure V ⊆ Uᶜ :=
    closure_minimal (disjoint_left.mp h.left_right.symm) h.left.isClosed_compl
  have he : c x ≤ infDist x U := h₂ hx.2
  exact ⟨le_antisymm (h₁ hx.1) he,hv,fun hz => hz.elim (hu hv) (fun hh => he.not_gt hh.2)⟩

theorem nearest_across (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (hv : x ∈ closure V) (hp : p ∈ ball q l) (he : infDist x U = dist x p) :
    p ∈ closure V := by
  rcases (show 0 ≤ dist x p from dist_nonneg).eq_or_lt with h|h
  · rwa [←dist_eq_zero.mp h.symm]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
  have hn : ¬ Disjoint (ball p (min ε δ)) (ball x (dist x p)) := by
    rw [disjoint_ball_ball_iff (lt_min hε hδ) h,dist_comm p x]
    exact not_le.mpr (lt_add_of_pos_left _ (lt_min hε hδ))
  obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp hn
  refine ⟨z,hi _ (hsub (ball_subset_ball (min_le_right _ _) hz)) ?_,
    mem_ball'.mp (ball_subset_ball (min_le_left _ _) hz)⟩
  intro hu
  have hl := infDist_le_dist_of_mem (x := x) hu
  rw [infDist_closure,he,dist_comm x z] at hl
  exact (mem_ball.mp hw).not_ge hl

theorem nearest_interface (hn : U.Nonempty)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (hl : x ∈ ball q (l/2)) (hv : x ∈ closure V) (hd : infDist x U ≤ l/2) :
    ∃ p ∈ closure U ∩ closure V, p ∈ ball q l ∧ infDist x U = dist x p := by
  obtain ⟨p,hp,he⟩ := exists_mem_closure_infDist_eq_dist hn x
  have hm : p ∈ ball q l := by
    rw [mem_ball] at hl ⊢
    linarith only [dist_triangle_left p q x,he,hl,hd]
  exact ⟨p,⟨hp,nearest_across hi hv hm he⟩,hm,he⟩

end UniqueCFT.Entropy.Planar.PlanePartition
end
