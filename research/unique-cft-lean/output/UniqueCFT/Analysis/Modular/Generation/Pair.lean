module

public import UniqueCFT.Analysis.Modular.Logarithm.Polar
import Mathlib.Tactic.Module

/-! An intertwining pair for Tomita graphs on different Hilbert
spaces transports both blocks of the orthogonal projection. The
second component of the weighted projection then transports the
polar antiunitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open ClosedSubmodule ContinuousLinearMap Logarithm Filter
open scoped InnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem graph_normal (S : StandardSubspace E) (x : E) {u v : E} (hu : Graph S u v) :
    ⟪x,u⟫_ℝ = ⟪transform S x,u⟫_ℝ + ⟪flip S x,v⟫_ℝ := by
  rw [flip_symm, hu.equation, inner_sub_right, transform_symm_real, add_sub_cancel]

/-- Two adjoint graph containments give the two projection identities. -/
theorem transform_of_graph_pair (S : StandardSubspace E) (T : StandardSubspace H)
    (U V : E →L[ℂ] H)
    (h : ∀ x y, Graph S x y → Graph T (U x) (V y))
    (h' : ∀ z w, Graph T z w → Graph S (adjoint U z) (adjoint V w)) (x : E) :
    transform T (U x) = U (transform S x) ∧ flip T (U x) = V (flip S x) := by
  have he (z w : H) (hz : Graph T z w) :
      ⟪transform T (U x) - U (transform S x), z⟫_ℝ +
      ⟪flip T (U x) - V (flip S x), w⟫_ℝ = 0 := by
    have hr := graph_normal S x (h' _ _ hz)
    simp only [inner_real_eq_re_inner, adjoint_inner_right] at hr
    simp only [← inner_real_eq_re_inner] at hr
    rw [inner_sub_left, inner_sub_left, sub_add_sub_comm, ← graph_normal T (U x) hz, hr, sub_self]
  have h₀ := he _ _ ((transform_graph T (U x)).sub (h _ _ (transform_graph S x)))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₀
  obtain ⟨hu,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h₀
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))⟩

private theorem resolver_eq_solution (S : StandardSubspace E) {t : ℝ} (ht : 0 < t)
    {x w : E} (hw : x = w - transform S w + t • transform S w) : resolver S t x = w := by
  have hs := resolver_step S w ht
  rw [hw, map_add, map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul, hs]
  module

/-- Graph intertwiners may act differently on the two factors. -/
theorem polar_of_graph_pair (S : StandardSubspace E) (T : StandardSubspace H)
    (U V : E →L[ℂ] H)
    (h : ∀ x y, Graph S x y → Graph T (U x) (V y))
    (h' : ∀ z w, Graph T z w → Graph S (adjoint U z) (adjoint V w)) (x : E) :
    polar T (U x) = V (polar S x) := by
  refine polar_eq_of_frequently_resolver (S := T) (T := S) (x := U x) (y := x)
    (i := ContinuousLinearMap.id ℝ H) (j := V.restrictScalars ℝ) ?_
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := zero_lt_one.trans ht
  obtain ⟨w,hw,_⟩ := exists_solution S x hp
  obtain ⟨hu,hv⟩ := transform_of_graph_pair S T U V h h' w
  have ht' : U x = U w - transform T (U w) + t • transform T (U w) := by
    rw [hu, hw, map_add, map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [resolver_eq_solution S hp hw, resolver_eq_solution T hp ht']
  exact hv

end UniqueCFT.Modular
end
