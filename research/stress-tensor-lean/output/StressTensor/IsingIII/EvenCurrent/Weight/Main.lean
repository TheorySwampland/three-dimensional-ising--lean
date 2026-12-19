module

public import StressTensor.IsingIII.EvenCurrent.Weight.Entry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The product rule leaves all but one of the word indices unchanged.
Summing over the output word then reduces to summing over the one free
coordinate. No symmetry is needed of the array being transported. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open QFTInfra.Foundation UniqueCFT UniqueCFT.Observation UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open Function (update)

variable {m : ℕ}

private theorem unchanged_slots (v w : Rank.Index m) (k : Fin m) :
    (∏ l ∈ Finset.univ.erase k, if v l = w l then (1 : ℝ) else 0) =
      ∑ j : Fin 3, if update v k j = w then (1 : ℝ) else 0 := by
  have he : (∀ l ∈ Finset.univ.erase k, v l = w l) ↔ update v k (w k) = w := by
    constructor
    · intro h
      funext l
      by_cases hl : l = k
      · subst l
        rw [Function.update_self]
      rw [Function.update_of_ne hl, h l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)]
    · intro h l hl
      have hh := congrFun h l
      rwa [Function.update_of_ne (Finset.mem_erase.mp hl).1] at hh
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, he]
  rw [Finset.sum_eq_single (w k)]
  · intro j _ hj
    apply ite_eq_right
    intro h
    exact hj (by simpa only [Function.update_self] using congrFun h k)
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem one_slot_sum (v : Rank.Index m) (k : Fin m)
    (G : Fin 3 → ℝ) (F : Rank.Index m → ℝ) :
    (∑ w : Rank.Index m,
      (∏ l ∈ Finset.univ.erase k, if v l = w l then (1 : ℝ) else 0) * G (w k) * F w) =
      ∑ j, G j * F (update v k j) := by
  simp only [unchanged_slots v _ k, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq, Function.update_self]

/-- First variation of the complete Cartesian index sum along a special
conformal ray. The length contribution occurs once per tensor slot. -/
theorem hasDerivAt_frameWeight_sum (x : Point 2) (v : Rank.Index m) (a : Fin 3)
    (F : Rank.Index m → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ w, frameWeight (t • axis a) x v w * F w)
      (2 * ((∑ k, (x (v k) * F (update v k a) -
        if v k = a then ∑ j : Fin 3, x j * F (update v k j) else 0)) -
        (m : ℝ) * (x a * F v))) 0 := by
  have hw (w : Rank.Index m) := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun k (t : ℝ) => specialDenom (t • axis a) x * localFrame (t • axis a) x (v k) (w k))
    (f' := fun k => frameRate x a (v k) (w k))
    (fun k _ => hasDerivAt_frameEntry x a (v k) (w k))
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hw w).mul_const (F w))).congr_deriv
  simp only [smul_eq_mul, zero_smul, frameEntry_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [one_slot_sum, frameRate_sum, Function.update_eq_self]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end StressTensor.IsingIII.EvenCurrent
