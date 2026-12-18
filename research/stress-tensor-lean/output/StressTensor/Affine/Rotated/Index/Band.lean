module

public import StressTensor.Affine.Rotated.Basic
public import StressTensor.Affine.Edge.Cut
import Mathlib.Data.Int.Interval

/-! A unit normal in three dimensions has a coordinate of modulus at
least one half. Keep the other two integer coordinates and record the
signed height in bins of width one half. This counts a tilted strip
without requiring a rational orientation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {U : Tensor} {D : Finset Site} {a : Site} {l : ℕ} {w : ℝ}

def height (U : Tensor) (d : Fin 3) (x : Site) : ℝ :=
  ∑ i, U i d * (x i:ℝ)

theorem column_large (hU : U.transpose * U = 1) (d : Fin 3) :
    ∃ i, 1/2 ≤ |U i d| := by
  have hsq : ∑ i, (U i d)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
      congrArg (fun A : Tensor => A d d) hU
  by_contra! h
  have hb (i) : (U i d)^2 < (1/2:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ (h i) (abs_nonneg _) (by decide)
  rw [Fin.sum_univ_three] at hsq
  linarith only [hb 0, hb 1, hb 2, hsq]

private def stripeKey (U : Tensor) (d j : Fin 3) (c : ℝ) (x : Site) : Site :=
  Function.update x j ⌊2 * (height U d x - c)⌋

private theorem stripe_injective (d j : Fin 3) (hj : 1/2 ≤ |U j d|) (c : ℝ) :
    Function.Injective (stripeKey U d j c) := by
  intro x y he
  have hx (i) (hi : i ≠ j) : x i = y i := by
    simpa only [stripeKey, Function.update_of_ne hi] using congrFun he i
  have hz : ⌊2 * (height U d x - c)⌋ = ⌊2 * (height U d y - c)⌋ := by
    simpa only [stripeKey, Function.update_self] using congrFun he j
  have hy := Int.floor_eq_iff.mp hz
  have hy' := Int.floor_eq_iff.mp (rfl : ⌊2*(height U d y-c)⌋ = _)
  have hd : |height U d x - height U d y| < 1/2 := by
    rw [abs_lt]
    constructor <;> linarith only [hy, hy']
  have heq : height U d x - height U d y = U j d * ((x j:ℝ) - y j) := by
    rw [height, height, ← Finset.sum_sub_distrib, Finset.sum_eq_single j, mul_sub]
    · intro i _ hi
      rw [hx i hi, sub_self]
    · simp
  funext i
  by_cases h : i = j
  · subst i
    by_contra hxy
    have hgap : (1:ℝ) ≤ |(x j:ℝ) - y j| := by
      exact_mod_cast (show (1:ℤ) ≤ |x j - y j| by
        have := abs_pos.mpr (sub_ne_zero.mpr hxy)
        omega)
    rw [heq, abs_mul] at hd
    exact hd.not_ge (hj.trans (le_mul_of_one_le_right (abs_nonneg _) hgap))
  exact hx i h

theorem band_count (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (d : Fin 3) (c : ℝ) (hw : 1 ≤ w) :
    ((D.filter fun x => |height U d x - c| ≤ 4*w).card:ℝ) ≤ 20*w*(l:ℝ)^2 := by
  obtain ⟨j, hj⟩ := column_large hU d
  let n := ⌈8*w⌉₊
  let I (i : Fin 3) := Finset.Ico (a i) (a i + l)
  let J (i : Fin 3) := if i = j then Finset.Icc (-(n:ℤ)) n else I i
  have hi (i : Fin 3) : (I i).card = l := by unfold I; rw [Int.card_Ico]; omega
  have hc : (Fintype.piFinset J).card = (2*n+1)*l^2 := by
    have hcc : (Finset.Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset, Fin.prod_univ_three]
    fin_cases j <;> simp [J, hi, hcc] <;> ring
  have hb : (D.filter fun x => |height U d x - c| ≤ 4*w).card ≤ (Fintype.piFinset J).card := by
    refine Finset.card_le_card_of_injOn (stripeKey U d j c) ?_ (stripe_injective d j hj c).injOn
    intro x hx
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases he : i = j
    · subst i
      have hn : 8*w ≤ (n:ℝ) := Nat.le_ceil _
      rw [abs_le] at h'
      simp only [J, ite_true, Finset.mem_Icc, stripeKey, Function.update_self]
      rw [Int.le_floor]
      conv_rhs => rw [← Int.lt_add_one_iff, Int.floor_lt]
      push_cast
      constructor <;> linarith only [h', hn]
    simp [J, he, stripeKey]
    exact Finset.mem_Ico.mpr ((hD x).mp h i)
  rw [hc] at hb
  have hn : (n:ℝ) < 8*w+1 := Nat.ceil_lt_add_one (by positivity)
  refine (Nat.cast_le.mpr hb).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [hw,hn]) (sq_nonneg _)

end StressTensor.Affine.Rotated
end
