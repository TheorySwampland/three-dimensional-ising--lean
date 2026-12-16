module

public import UniqueCFT.Geometry.Pulse.SliceRegion
public import UniqueCFT.Geometry.Pulse.NotchBox
public import UniqueCFT.Geometry.Wedge.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local change and a disjoint remote change of a null profile

The remote change may have either sign. Its shadow must miss the larger
square in the plane on both sides of the original cut. No bound on its
support or Lipschitz constant is required across the family of changes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {w : ℝ} {f g : Profile}

/-- A compact Lipschitz profile on the whole transverse line. -/
structure Regular (g : Profile) : Prop where
  continuous : Continuous g
  compact : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → g x = 0
  slope : ∃ L : ℝ, 0 ≤ L ∧ Slope g L

structure Remote (w : ℝ) (g : Profile) : Prop extends Regular g where
  pos : 0 < w
  flat : ∀ x, |x| ≤ 3*w → g x = 0
  project : ∀ z : ℂ, |z.re| ≤ 2*w → |z.im| ≤ 2*w →
    ∀ x, g x ≠ 0 → spacelike (plane z) (0,x,g x)

/-- A continuous change on the marked interval. -/
structure Small (w : ℝ) (f : Profile) : Prop where
  pos : 0 < w
  continuous : Continuous f
  nonneg : 0 ≤ f
  height : ∀ x, f x ≤ w/64
  support : ∀ x, f x ≠ 0 → |x| ≤ w/64

/-- Larger margins are used when approximating from either side. -/
structure Inner (w : ℝ) (f : Profile) : Prop extends Regular f where
  pos : 0 < w
  nonneg : 0 ≤ f
  height : ∀ x, f x ≤ w/8
  support : ∀ x, f x ≠ 0 → |x| ≤ w/8

namespace Regular

theorem zero : Regular 0 :=
  ⟨continuous_const, ⟨1,one_pos,fun _ _ => rfl⟩, ⟨0,le_rfl,fun x y => by simp⟩⟩

theorem bounded (h : Regular g) : ∃ M, ∀ x, |g x| ≤ M := by
  obtain ⟨R,_,hr⟩ := h.compact
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨max 0 M, fun x => ?_⟩
  rcases le_total R |x| with he | he
  · rw [hr x he,abs_zero]; exact le_max_left _ _
  exact (hM x (abs_le.mp he)).trans (le_max_right _ _)

theorem subquadratic (h : Regular g) : Subquadratic g := by
  obtain ⟨_,hm⟩ := h.bounded
  exact Subquadratic.of_bounded hm

theorem add (h : Regular g) (k : Regular f) : Regular (g+f) := by
  obtain ⟨R,hr,hu⟩ := h.compact
  obtain ⟨S,_,hv⟩ := k.compact
  obtain ⟨K,hK,hk⟩ := h.slope
  obtain ⟨L,hL,hl⟩ := k.slope
  refine ⟨h.continuous.add k.continuous,⟨max R S,hr.trans_le (le_max_left _ _),?_⟩,
    ⟨K+L,add_nonneg hK hL,?_⟩⟩
  · intro x hx
    rw [Pi.add_apply,hu x ((le_max_left _ _).trans hx),hv x ((le_max_right _ _).trans hx),
      add_zero]
  · intro x y
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hk x y) (hl x y))

theorem neg (h : Regular g) : Regular (-g) := by
  obtain ⟨R,hr,hu⟩ := h.compact
  obtain ⟨K,hK,hk⟩ := h.slope
  exact ⟨h.continuous.neg,⟨R,hr,fun x hx => by rw [Pi.neg_apply,hu x hx,neg_zero]⟩,
    K,hK,hk.neg⟩

end Regular

theorem Remote.zero (hw : 0 < w) : Remote w 0 :=
  ⟨Regular.zero,hw,fun _ _ => rfl,fun _ _ _ _ he => (he rfl).elim⟩

theorem Small.zero (hw : 0 < w) : Small w 0 :=
  ⟨hw,continuous_const,le_rfl,fun _ => (div_pos hw (by norm_num)).le,
    fun _ he => (he rfl).elim⟩

theorem Small.bounded (h : Small w f) : ∀ x, |f x| ≤ w/64 :=
  fun x => (abs_of_nonneg (h.nonneg x)).trans_le (h.height x)

theorem Small.subquadratic (h : Small w f) : Subquadratic f :=
  Subquadratic.of_bounded h.bounded

end UniqueCFT.Geometry.Pulse.Short
end
