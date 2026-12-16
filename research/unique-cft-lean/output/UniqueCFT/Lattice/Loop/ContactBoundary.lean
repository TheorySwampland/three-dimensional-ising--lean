module

public import UniqueCFT.Entropy.Loop.Actual
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The frontier of a circular sweep is covered by four circles. At an
interior nearest center the displacement is radial. This gives one
rectifiable cover even for the long arcs crossing the argument cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Filter Set Metric Real Narrow
open scoped Topology

variable {d r a b θ : ℝ} {z : ℂ}

theorem region_open (d r a b : ℝ) : IsOpen (region d r a b) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem closed_hit (hab : a ≤ b) (hz : z ∈ closure (region d r a b)) :
    ∃ θ ∈ Icc a b, dist z (orbit d θ) ≤ r := by
  have hc : Continuous (orbit d) := continuous_const.mul
    (continuous_subtypeVal.comp Circle.exp.continuous)
  obtain ⟨θ,hθ,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (f := fun t => dist z (orbit d t)) (continuous_const.dist hc).continuousOn
  refine ⟨θ,hθ,le_of_not_gt fun h => ?_⟩
  obtain ⟨w,hw,he⟩ := Metric.mem_closure_iff.mp hz _ (sub_pos.mpr h)
  obtain ⟨φ,hφ,hh⟩ := mem.mp hw
  exact (hm hφ).not_gt ((dist_triangle z w _).trans_lt (by linarith only [he,hh]))

private theorem projection_eq_norm (h : Gap d r) (hθ : θ ∈ Ioo a b)
    (he : dist z (orbit d θ) = r)
    (hm : ∀ t ∈ Icc a b, r ≤ dist z (orbit d t)) : projection z θ = ‖z‖ := by
  have hp : 0 < 2*d := mul_pos two_pos h.large
  have he' := distance_sq z d θ
  rw [he] at he'
  have hn : 0 ≤ projection z θ := nonneg_of_mul_nonneg_right
    (by linarith only [he',sq_nonneg ‖z‖,sq_nonneg r,h.spaced]) hp
  have hx : IsLocalMax (projection z) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    have hd := pow_le_pow_left₀ h.pos.le (hm t (Ioo_subset_Icc_self ht)) 2
    rw [distance_sq] at hd
    exact le_of_mul_le_mul_left (by linarith only [he',hd]) hp
  have hder : HasDerivAt (projection z) (z.re * -sin θ + z.im * cos θ) θ :=
    ((hasDerivAt_cos θ).const_mul z.re).add ((hasDerivAt_sin θ).const_mul z.im)
  have heq := hx.hasDerivAt_eq_zero hder
  apply (sq_eq_sq₀ hn (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,projection]
  linear_combination (z.re^2 + z.im^2) * sin_sq_add_cos_sq θ -
    (z.re * -sin θ + z.im * cos θ) * heq

theorem Gap.frontier_subset (h : Gap d r) (a b : ℝ) :
    frontier (region d r a b) ⊆
      Metric.sphere (orbit d a) r ∪ Metric.sphere (orbit d b) r ∪
        Metric.sphere 0 (d-r) ∪ Metric.sphere 0 (d+r) := by
  intro z hz
  rw [(region_open _ _ _ _).frontier_eq] at hz
  have hm : ∀ t ∈ Icc a b, r ≤ dist z (orbit d t) :=
    fun t ht => le_of_not_gt fun hv => hz.2 (mem.mpr ⟨t,ht,hv⟩)
  have hab : a ≤ b := by
    obtain ⟨w,hw,_⟩ := Metric.mem_closure_iff.mp hz.1 1 one_pos
    obtain ⟨_,ht,_⟩ := mem.mp hw
    exact ht.1.trans ht.2
  obtain ⟨θ,hθ,he⟩ := closed_hit hab hz.1
  have hv := le_antisymm he (hm θ hθ)
  rcases hθ.1.eq_or_lt with h₁|h₁
  · subst θ; exact Or.inl (Or.inl (Or.inl (mem_sphere.mpr hv)))
  rcases hθ.2.eq_or_lt with h₂|h₂
  · subst θ; exact Or.inl (Or.inl (Or.inr (mem_sphere.mpr hv)))
  have hu := distance_sq z d θ
  rw [hv,projection_eq_norm h ⟨h₁,h₂⟩ hv hm] at hu
  have hx : (‖z‖-d)^2 = r^2 := by linarith only [hu]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with ht|ht
  · exact Or.inr (mem_sphere.mpr (by rw [dist_zero_right]; linarith only [ht]))
  exact Or.inl (Or.inr (mem_sphere.mpr (by rw [dist_zero_right]; linarith only [ht])))

theorem Gap.frontier_cover (h : Gap d r) (a b : ℝ) : CurveCover (frontier (region d r a b)) :=
  ((((CurveCover.sphere _ _).union (CurveCover.sphere _ _)).union
    (CurveCover.sphere _ _)).union (CurveCover.sphere _ _)).mono (h.frontier_subset a b)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
