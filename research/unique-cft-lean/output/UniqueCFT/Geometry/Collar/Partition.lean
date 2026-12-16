module

public import UniqueCFT.Geometry.Collar.Band
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact partition of the thin annulus, including the angular
boundaries. Both guard strips are read before the two wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric MeasureTheory

variable {s r t η : ℝ} {z : ℂ}

theorem dir_measurable : Measurable dir :=
  Complex.continuous_re.measurable.div continuous_norm.measurable

theorem edge_measurable (s r t η : ℝ) : Measurable (edge s r t η) := by
  have hd := dir_measurable
  unfold edge
  fun_prop

theorem guard_measurable (s r t η : ℝ) (i : Bool) : MeasurableSet (guard s r t η i) := by
  have hs : MeasurableSet (shell s r) := measurableSet_ball.inter measurableSet_ball.compl
  have hb : MeasurableSet (base s r t η) :=
    measurableSet_lt continuous_norm.measurable (edge_measurable _ _ _ _)
  cases i
  · exact hs.inter (hb.inter (measurableSet_lt Complex.continuous_im.measurable measurable_const))
  exact hs.inter (hb.inter (measurableSet_lt measurable_const Complex.continuous_im.measurable))

theorem wing_measurable (s r t η : ℝ) (i : Bool) : MeasurableSet (wing s r t η i) := by
  have hs : MeasurableSet (shell s r) := measurableSet_ball.inter measurableSet_ball.compl
  have hb : MeasurableSet (base s r t η) :=
    measurableSet_lt continuous_norm.measurable (edge_measurable _ _ _ _)
  cases i
  · exact hs.inter (hb.compl.inter (measurableSet_lt dir_measurable measurable_const))
  exact hs.inter (hb.compl.inter (measurableSet_lt measurable_const dir_measurable))

namespace Valid

variable (h : Valid s r t η)
include h

theorem guarded (hz : z ∈ shell s r) (hb : z ∈ base s r t η) :
    z ∈ guard s r t η true ∪ guard s r t η false := by
  rcases lt_trichotomy 0 z.im with him|him|him
  · exact Or.inl ⟨hz,hb,him⟩
  · have hn : 0 < ‖z‖ := h.inner.trans_le (mem_shell.mp hz).2
    have he : ‖z‖ = |z.re| := by
      rw [← sq_eq_sq₀ hn.le (abs_nonneg _),sq_abs,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,← him]
      ring
    have h₀ : dir z = 1 ∨ dir z = -1 := by
      rcases le_total 0 z.re with hp|hp
      · rw [abs_of_nonneg hp] at he
        exact Or.inl (by rw [dir,← he,div_self hn.ne'])
      rw [abs_of_nonpos hp] at he
      exact Or.inr ((div_eq_iff hn.ne').mpr (by linarith))
    have h₁ : η ≤ |dir z-t| := by
      rcases h₀ with h₀ | h₀
      · exact le_trans (by linarith only [h₀,h.high] : η ≤ dir z-t) (le_abs_self _)
      exact le_trans (by linarith only [h₀,h.low] : η ≤ -(dir z-t)) (neg_le_abs _)
    have hl : ‖z‖ < edge s r t η z := hb
    rw [h.clipped h₁] at hl
    exact (hl.not_ge (mem_shell.mp hz).2).elim
  exact Or.inr ⟨hz,hb,him⟩

theorem outside (hz : z ∈ shell s r) (hb : z ∉ base s r t η) :
    z ∈ wing s r t η true ∪ wing s r t η false := by
  rcases lt_trichotomy t (dir z) with he|he|he
  · exact Or.inl ⟨hz,hb,he⟩
  · have hf := h.full (z := z) (by rw [he,sub_self,abs_zero]; exact (half_pos h.width).le)
    exact (hb (show ‖z‖ < edge s r t η z by rw [hf]; exact (mem_shell.mp hz).1)).elim
  exact Or.inr ⟨hz,hb,he⟩

theorem cover : shell s r ⊆ guard s r t η true ∪ guard s r t η false ∪
    wing s r t η true ∪ wing s r t η false := by
  intro z hz
  by_cases hb : z ∈ base s r t η
  · exact Or.inl (Or.inl (h.guarded hz hb))
  rcases h.outside hz hb with hx|hx
  · exact Or.inl (Or.inr hx)
  exact Or.inr hx

theorem fill : ball (0:ℂ) s ∪ guard s r t η true ∪ guard s r t η false = base s r t η := by
  refine Subset.antisymm
    (union_subset (union_subset (ball_base _ _ _ _) fun _ hz => hz.2.1) fun _ hz => hz.2.1) ?_
  intro z hz
  by_cases hb : z ∈ ball (0:ℂ) s
  · exact Or.inl (Or.inl hb)
  rcases h.guarded ⟨h.base_ball hz,hb⟩ hz with hx|hx
  · exact Or.inl (Or.inr hx)
  exact Or.inr hx

end Valid
end UniqueCFT.Geometry.Collar.Band
end
