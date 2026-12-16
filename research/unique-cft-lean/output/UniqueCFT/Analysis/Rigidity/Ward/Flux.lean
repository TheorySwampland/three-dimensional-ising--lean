module

public import UniqueCFT.Analysis.Rigidity.Ward.Flow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-! The annulus integral is normalized to vanish at log radius zero.
Its derivative at zero determines the entire conjugation cocycle.
This absorbs the constant contributed by smoothing the radial cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flux (D : E →L[ℝ] E) (J : ℝ → E →L[ℝ] E) (S : E →L[ℝ] E) : Prop where
  add : ∀ s t x, J (s+t) x = J s x + twist D D (J t) s x
  derivative : ∀ x, HasDerivAt (fun s => J s x) (S x) 0

variable {D S : E →L[ℝ] E} {J : ℝ → E →L[ℝ] E}
    (h : Flux D J S)

include h

theorem Flux.zero : J 0 = 0 := by
  ext x
  have he := h.add 0 0 x
  rw [add_zero,twist_zero] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem Flux.deriv [CompleteSpace E] (t : ℝ) (x : E) :
    HasDerivAt (fun s => J s x) (S x + J t (D x) - D (J t x)) t := by
  have ht := twist_vector D D (J t) 0 x
  rw [twist_zero] at ht
  have hs := ((h.derivative x).add ht).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul,← add_sub_assoc] at hs
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    change J s x = J (s-t) x + twist D D (J t) (s-t) x
    rw [← h.add,sub_add_cancel])

theorem Flux.radial [CompleteSpace E] (t : ℝ) (x : E) :
    HasDerivAt (fun s => J s x) (twist D D S t x) t := by
  have h₀ := h.derivative (flow D t x)
  have ht := ((flow D (-t)).hasFDerivAt.comp_hasDerivAt 0 h₀).const_add (J t x)
  have hs := ht.scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [one_smul] at hs
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change J s x = J t x + twist D D (J (s-t)) t x
  rw [← h.add,add_sub_cancel]

theorem Flux.commutator [CompleteSpace E] (t : ℝ) (x : E) :
    twist D D S t x + (D (J t x) - J t (D x)) = S x := by
  rw [(h.radial t x).unique (h.deriv t x)]
  abel

end UniqueCFT.Rigidity.Ward
end
