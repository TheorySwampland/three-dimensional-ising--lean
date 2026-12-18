module

public import UniqueCFT.Lattice.Collision.Regular
import Mathlib.Tactic.Linarith

/-! Enlarge the two fixed constants in the finite projection theorem.
At scales smaller than a lattice spacing we charge the cost at radius
one and can omit the projection entirely. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

/-- Elementary and transfer bounds that also cover unresolved sites. -/
structure Tool (ν : CriticalState) extends Lattice.Collision.Transfer ν where
  one : 1 ≤ C
  atom : 4 ≤ A * Real.sqrt (density ν 1)

variable {ν : CriticalState}

theorem exists_tool (ν : CriticalState) : Nonempty (Tool ν) := by
  obtain ⟨u⟩ := transfer_exists ν
  let A := max u.A (4 / Real.sqrt (density ν 1))
  have hA : u.A ≤ A := le_max_left _ _
  have hC : u.C ≤ max u.C 1 := le_max_left _ _
  refine ⟨{ b := u.b, large := u.large, C := max u.C 1, positive := u.positive.trans_le hC
            A := A, arm_pos := u.arm_pos.trans_le hA
            center := ?_, step := ?_, even := ?_, odd := ?_, one := le_max_right _ _
            atom := ?_ }⟩
  · intro D o t h ht σ
    exact (u.center h ht σ).trans (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
  · intro D o t h ht e he σ
    exact (u.step h ht he σ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))
  · intro D o r R F M hr hR hf hp hm σ
    have h := density_pos ν hr
    have h' := density_pos ν (hr.trans_le (u.mono_radius hR))
    exact (u.even hr hR hf hp hm σ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (div_nonneg h'.le h.le))
      ((abs_nonneg _).trans (hm σ)))
  · intro D o r R F M hr hR hf hp hm σ
    exact (u.odd hr hR hf hp hm σ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      ((abs_nonneg _).trans (hm σ)))
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr (density_pos ν Nat.one_pos))).mp (le_max_right _ _)

namespace Tool

variable (u : Tool ν)

theorem pair_one : 4 ≤ u.pairCost 1 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) u.atom 2
  rw [mul_pow, Real.sq_sqrt (density_pos ν Nat.one_pos).le] at h
  rw [Lattice.Collision.Transfer.pairCost, Nat.cast_one, div_one]
  exact le_trans (by norm_num : (4 : ℝ) ≤ 4 ^ 2) h

theorem pair_gap_one : 4 ≤ u.C * (density ν 1 / density ν 1) * u.pairCost 1 := by
  rw [div_self (density_pos ν Nat.one_pos).ne', mul_one]
  exact u.pair_one.trans (le_mul_of_one_le_left (by linarith [u.pair_one]) u.one)

theorem raw_one : 2 ≤ u.A * Real.sqrt (density ν 1) / ((1 : ℕ) : ℝ) *
    (u.A * Real.sqrt (density ν 1)) * (u.A * Real.sqrt (density ν 1)) := by
  rw [Nat.cast_one, div_one]
  have h : 1 ≤ u.A * Real.sqrt (density ν 1) := by linarith [u.atom]
  have hp : 0 ≤ u.A * Real.sqrt (density ν 1) := zero_le_one.trans h
  exact le_trans (by linarith [u.atom] : 2 ≤ u.A * Real.sqrt (density ν 1))
    ((le_mul_of_one_le_right hp h).trans (le_mul_of_one_le_right (mul_nonneg hp hp) h))

theorem centered_one :
    4 ≤ u.C * (density ν 1 / density ν 1) * u.pairCost 1 *
      (u.A * Real.sqrt (density ν 1)) :=
  u.pair_gap_one.trans (le_mul_of_one_le_right (by linarith [u.pair_gap_one])
    (by linarith [u.atom]))

theorem odd_one {M : ℝ} (h : 0 ≤ M) :
    M ≤ u.C * Real.sqrt (density ν 1 / density ν 1) * M := by
  rw [div_self (density_pos ν Nat.one_pos).ne', Real.sqrt_one, mul_one]
  exact le_mul_of_one_le_left h u.one

end Tool

/-- The subtraction in a finite volume is by its own exact mean.
Antisymmetry will hold after passage to the critical state. -/
def fluct (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) : ℝ :=
  pairStep D x y e σ - expectation D (pairStep D x y e)

def fluctTriple (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) : ℝ :=
  fluct D x y e σ * spinAt D z σ

theorem pair_two (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) :
    |pairStep D x y e σ| ≤ 2 := by
  change |step D x e σ * spinAt D y σ| ≤ _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (spin_le _ _ _)).trans (step_le_two _ _ _ _)

theorem fluct_four (D : Finset Site) (x y e : Site) (σ : ↥D → Bool) :
    |fluct D x y e σ| ≤ 4 :=
  (abs_sub _ _).trans ((add_le_add (pair_two D x y e σ)
    (average_bounded _ _ (pair_two D x y e))).trans_eq (by norm_num))

theorem fluctTriple_four (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) :
    |fluctTriple D x y z e σ| ≤ 4 := by
  rw [fluctTriple, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (spin_le _ _ _)).trans (fluct_four _ _ _ _ _)

theorem rawTriple_two (D : Finset Site) (x y z e : Site) (σ : ↥D → Bool) :
    |rawTriple D x y z e σ| ≤ 2 := by
  rw [rawTriple, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (spin_le _ _ _)).trans (pair_two _ _ _ _ _)

end StressTensor.Affine.Collision
end
