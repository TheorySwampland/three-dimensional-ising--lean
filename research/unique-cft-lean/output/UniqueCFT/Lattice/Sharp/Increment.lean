module

public import UniqueCFT.Lattice.TwoPoint.Reflection
public import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Sliding.Difference

/-!
# Off-diagonal continuity at a finite lattice scale

Reflection Cauchy–Schwarz reduces a spatial increment to an axial
difference. Convexity of the axial two-point function then gives an
explicit square-root modulus, also for points of different parity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Sliding

variable (ν : CriticalState)

private theorem interval_upper (a : ℕ → ℝ) (h : Antitone (dec a)) (m r : ℕ) :
    a m - a (m + r) ≤ r * dec a m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hd := h (Nat.le_add_right m r)
    rw [← Nat.add_assoc, Nat.cast_succ]
    change a (m + r) - a (m + r + 1) ≤ dec a m at hd
    linarith only [hd, ih]

theorem axial_increment {m d : ℕ} (hd : 2 * m ≤ d) (r : ℕ) :
    m * (axialCorrelation ν d - axialCorrelation ν (d + r)) ≤
      r * axialCorrelation ν m := by
  let a := axialCorrelation ν
  have ha : Antitone (dec a) := by
    apply dec_antitone
    intro n
    simp only [dec, a]
    linarith only [ν.axial_convex n]
  have h : (m : ℝ) * dec a d ≤ a m := by
    calc
      _ ≤ (m : ℝ) * dec a (m + m) :=
        mul_le_mul_of_nonneg_left (ha (by omega)) (Nat.cast_nonneg _)
      _ ≤ _ := (interval_drop ha m m).trans (sub_le_self _ (ν.spinCorrelation_nonneg _))
  refine (mul_le_mul_of_nonneg_left (interval_upper a ha d r) (Nat.cast_nonneg m)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem positive_increment {m r : ℕ} {x y : Site} (i : Fin 3)
    (hx : 8 * (m : ℤ) ≤ x i) (hr : r ≤ m) (hy : ∀ j, ((y - x) j).natAbs ≤ r) :
    (m : ℝ) * (spinCorrelation ν x - spinCorrelation ν y)^2 ≤
      12 * (r : ℝ) * axialCorrelation ν m ^ 2 := by
  let k := 2 * (m : ℤ)
  let d := (2 * (x i - k)).natAbs - 2 * r
  have hxy := hy i
  rw [Pi.sub_apply] at hxy
  have hd : 2 * m ≤ d := by dsimp [d, k]; omega
  let z := Function.update (y - x) i (x i + y i - 2 * k)
  have hsum : ∑ j, (z j).natAbs ≤ d + 6 * r := by
    calc
      _ ≤ ∑ j : Fin 3, ((if j = i then d + 3 * r else 0) + r) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · subst j
          simp only [z, d, k, Function.update_self, ↓reduceIte]
          omega
        · simpa only [z, Function.update_of_ne hji, ite_eq_right hji, zero_add] using hy j
      _ = _ := by simp [Finset.sum_add_distrib]; omega
  have ha : spinCorrelation ν (Pi.single i (2 * k)) ≤ axialCorrelation ν m := by
    refine (ν.spinCorrelation_le_axial _ i).trans (ν.axial_antitone ?_)
    simp only [Pi.single_eq_same, k]
    omega
  have hb : spinCorrelation ν (Pi.single i (2 * (x i - k))) ≤ axialCorrelation ν d := by
    refine (ν.spinCorrelation_le_axial _ i).trans (ν.axial_antitone ?_)
    rw [Pi.single_eq_same]
    exact Nat.sub_le _ _
  have hc : spinCorrelation ν (Pi.single i (2 * (y i - k))) ≤ axialCorrelation ν d := by
    refine (ν.spinCorrelation_le_axial _ i).trans (ν.axial_antitone ?_)
    simp only [Pi.single_eq_same, d, k]
    omega
  have hz : axialCorrelation ν (d + 6 * r) ≤ spinCorrelation ν z :=
    (ν.axial_antitone hsum).trans (ν.axial_le_spinCorrelation z)
  have hh := two_point_reflection ν i x y k (by dsimp [k]; omega)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hstep : (spinCorrelation ν x - spinCorrelation ν y)^2 ≤
      axialCorrelation ν m * (2 * (axialCorrelation ν d - axialCorrelation ν (d + 6 * r))) := by
    refine hh.trans ((mul_le_mul_of_nonneg_left ?_ (ν.spinCorrelation_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num) (sub_nonneg.mpr
        (ν.axial_antitone (Nat.le_add_right d (6 * r)))))))
    dsimp only [z] at hz
    linarith only [hb, hc, hz]
  have hdrop := axial_increment ν hd (6 * r)
  push_cast at hdrop
  linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hdrop (show 0 ≤ axialCorrelation ν m from ν.spinCorrelation_nonneg _)]

/-- The increment estimate holds uniformly in direction and at every
positive separation, without passage to a scaling limit. -/
theorem correlation_increment {m r : ℕ} {x y : Site}
    (hx : 8 * m ≤ latticeRadius x) (hr : r ≤ m) (hy : latticeRadius (y - x) ≤ r) :
    (m : ℝ) * (spinCorrelation ν x - spinCorrelation ν y)^2 ≤
      12 * (r : ℝ) * axialCorrelation ν m ^ 2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natAbs)
  rw [latticeRadius, hi] at hx
  rw [← ν.spinCorrelation_abs x, ← ν.spinCorrelation_abs y]
  refine positive_increment ν i ?_ hr ?_
  · rw [← Int.natCast_natAbs]
    omega
  · intro j
    have hj := (Finset.le_sup (f := fun l => ((y - x) l).natAbs) (Finset.mem_univ j)).trans hy
    rw [Pi.sub_apply] at hj
    change (|y j| - |x j|).natAbs ≤ r
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    omega

end UniqueCFT.Sharp

end
