module

public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Basic
import Mathlib.Tactic.Linarith

/-! Three permutations of the same quadratic test isolate one stress
moment. The stress trace drops out after contraction, leaving only
the antisymmetric part of the current flux. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Flux

/-- The two ways of differentiating a quadratic coordinate weight. -/
def Balance (L R : Moment) : Prop :=
  ∀ a b c j, R c a b j + R a c b j = L c b a j + L a b c j

variable {L R : Moment}

/-- Twice the dilation flux is a sum of rotation fluxes. -/
theorem Balance.contraction (h : Balance L R) (hs : ∀ a b c j, R a b c j = R a c b j)
    (ht : ∀ a b, ∑ j, L a b j j = 0) (a b : Fin 3) :
    2 * ∑ j, R j a b j =
      ∑ j, ((L j b a j - L b j a j) + (L j a b j - L a j b j)) := by
  have he (j : Fin 3) :
      2 * R j a b j =
        ((L j b a j - L b j a j) + (L j a b j - L a j b j)) + L a b j j + L b a j j := by
    linarith only [h a b j j, h b a j j, h b j a j, hs j a b j, hs a j b j, hs b j a j]
  rw [Finset.mul_sum]
  simp_rw [he, Finset.sum_add_distrib, ht, add_zero]

theorem Balance.dilation_zero (h : Balance L R) (hs : ∀ a b c j, R a b c j = R a c b j)
    (ht : ∀ a b, ∑ j, L a b j j = 0) (hr : ∀ a b i j, L a b i j = L b a i j)
    (a b : Fin 3) : ∑ j, R j a b j = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (show (2 : ℝ) ≠ 0 by norm_num)
  rw [h.contraction hs ht]
  exact Finset.sum_eq_zero fun j _ => by rw [hr j b, hr j a, sub_self, sub_self, add_zero]

end StressTensor.IsingIII.RadialSpin.Odd.Flux
