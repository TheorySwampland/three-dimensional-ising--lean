module

public import UniqueCFT.Lattice.Curve.CrossingAxis
public import UniqueCFT.Lattice.Curve.CrossingScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! An oriented rectangle around the small probe. Its short sides
are parallel to the inward axis. The level function is truncated
outside a bounded disk to allow a change of conformal frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.CrossingScale

open Set Metric Geometry.Kelvin
open scoped ComplexConjugate

variable {l κ b K ρ : ℝ} {q z e : ℂ} (g : CrossingScale l κ b K ρ)

def wall (q e z : ℂ) : ℝ :=
  max (-g.a) (min (g.a - |dot e (z-q)|) (2*ρ - |lateral e (z-q)|))

theorem wall_continuous (q e : ℂ) : Continuous (g.wall q e) := by
  unfold wall dot lateral
  fun_prop

theorem wall_constant (he : ‖e‖ = 1) (hz : z ∉ ball q (4*g.a)) :
    g.wall q e z = -g.a := by
  apply max_eq_left
  by_contra! h
  have hd : 4*g.a ≤ ‖z-q‖ := by rwa [← dist_eq_norm,← not_lt,← mem_ball]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  linarith only [hd,h₁,h₂,chart_norm he (z-q),g.narrow]

theorem wall_positive (he : ‖e‖ = 1) (hz : z ∈ closure (ball q ρ)) :
    0 < g.wall q e z := by
  have hn := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  rw [dist_eq_norm] at hn
  exact lt_of_lt_of_le (lt_min
      (sub_pos.mpr ((axial_bound he _).trans_lt (hn.trans_lt (by linarith [g.probe,g.narrow]))))
      (sub_pos.mpr ((lateral_bound he _).trans_lt (hn.trans_lt (by linarith [g.probe])))))
    (le_max_right _ _)

theorem wall_bounds (hz : 0 ≤ g.wall q e z) :
    |dot e (z-q)| ≤ g.a ∧ |lateral e (z-q)| ≤ 2*ρ := by
  have hh := le_min_iff.mp ((le_max_iff.mp hz).resolve_left (not_le.mpr (neg_neg_of_pos g.length)))
  exact ⟨sub_nonneg.mp hh.1,sub_nonneg.mp hh.2⟩

theorem wall_near (he : ‖e‖ = 1) (hz : 0 ≤ g.wall q e z) : dist z q < 2*g.a := by
  rw [dist_eq_norm]
  have hh := g.wall_bounds hz
  linarith only [hh.1,hh.2,chart_norm he (z-q),g.narrow]

theorem wall_inside (he : ‖e‖ = 1) (hz : 0 ≤ g.wall q e z) : z ∈ g.region q e :=
  Narrow.axialTube.contains g.radius.le (mem_ball.mpr ((g.wall_near he hz).trans g.short))

theorem wall_negative (he : ‖e‖ = 1) (hz : z ∈ closure (closure (g.region q e))ᶜ) :
    g.wall q e z < 0 := by
  by_contra! h
  have ho : IsOpen (g.region q e) := Narrow.axialTube.open_set
  have hi : (closure (g.region q e))ᶜ ⊆ (g.region q e)ᶜ :=
    compl_subset_compl.mpr subset_closure
  exact closure_minimal hi ho.isClosed_compl hz (g.wall_inside he h)

end UniqueCFT.Entropy.Sweep.Curve.CrossingScale
end
