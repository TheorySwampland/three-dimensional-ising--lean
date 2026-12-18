module

public import StressTensor.Affine.Partition.Hat
public import UniqueCFT.Lattice.Report.Seam.Cell
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Three-dimensional lattice hats, their common support and first differences.
The sum is exactly one, including lattice points on a cell face. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (coord_bound)

theorem mul_difference (a b u v : ℝ) :
    |a*u - b*v| ≤ |a-b| * |u| + |b| * |u-v| := by
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

private theorem prod_difference (f g : Fin 3 → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1) (r : ℝ) (h : ∀ i, |f i-g i| ≤ r)
    (s : Finset (Fin 3)) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((s.card:ℝ) * r)]
    refine (mul_difference ..).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => hf j)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Finset.prod_le_one₀ (fun j _ => hf j) (fun j _ => hf' j))).trans (h i)
    · rw [abs_of_nonneg (hg i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg' i)).trans ih

def weight (w : ℕ) (x i : Site) : ℝ :=
  ∏ d : Fin 3, hat w ((i d : ℝ) - x d)

variable {w N : ℕ}

theorem weight_nonneg (w : ℕ) (x i : Site) : 0 ≤ weight w x i :=
  Finset.prod_nonneg fun _ _ => hat_nonneg _ _

theorem weight_le (hw : 0 < (w:ℝ)) (x i : Site) : weight w x i ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => hat_nonneg _ _) (fun _ _ => hat_le hw _)

theorem coord_cast (i x : Site) (d : Fin 3) :
    |(i d:ℝ)-x d| = (((i-x) d).natAbs:ℝ) := by
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rfl

theorem coord_le (i x : Site) (d : Fin 3) :
    |(i d:ℝ)-x d| ≤ (latticeRadius (i-x):ℝ) := by
  rw [coord_cast]
  exact_mod_cast coord_bound (i-x) d

theorem weight_zero (hw : 0 < (w:ℝ)) (x i : Site)
    (h : (w:ℝ) ≤ latticeRadius (i-x)) : weight w x i = 0 := by
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j => ((i-x) j).natAbs)
  rw [latticeRadius, he] at h
  exact Finset.prod_eq_zero hd (hat_zero hw ((coord_cast i x d).symm ▸ h))

theorem weight_dif (hw : 0 < (w:ℝ)) (x i j : Site) :
    |weight w x i - weight w x j| ≤ 3 * ((latticeRadius (i-j):ℝ) / w) := by
  have h (d : Fin 3) : |hat w ((i d:ℝ) - x d) - hat w ((j d:ℝ) - x d)| ≤
      (latticeRadius (i-j):ℝ) / w := by
    refine (hat_dif hw _ _).trans (div_le_div_of_nonneg_right ?_ hw.le)
    rw [sub_sub_sub_cancel_right]
    exact coord_le _ _ _
  simpa only [weight, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    prod_difference _ _ (fun _ => hat_nonneg _ _) (fun _ => hat_le hw _)
      (fun _ => hat_nonneg _ _) (fun _ => hat_le hw _) _ h Finset.univ

def grid (w N : ℕ) (o : Site) : Finset Site :=
  (box N).image fun k => o + w • k

theorem sum_grid (hw : 0 < (w : ℝ)) (o i : Site)
    (h : (latticeRadius (i-o):ℝ) < w * (N:ℝ)) :
    ∑ x ∈ grid w N o, weight w x i = 1 := by
  have hin : Function.Injective (fun k : Site => o + w • k) := by
    intro k j he
    have he' : w • k = w • j := add_left_cancel he
    funext d
    have he'' := congrFun he' d
    simp only [Pi.smul_apply, nsmul_eq_mul] at he''
    exact mul_left_cancel₀ (show (w:ℤ) ≠ 0 by exact_mod_cast hw.ne') he''
  rw [grid, Finset.sum_image hin.injOn]
  have hc (k : Site) (d : Fin 3) : (i d:ℝ) - (↑((o+w • k) d):ℝ) =
      ((i d:ℝ)-o d) - (w:ℝ)*k d := by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        sub_add_eq_sub_sub]
  simp only [weight, hc]
  rw [box, Finset.sum_prod_piFinset (Finset.Icc (-(N:ℤ)) (N:ℤ)) (fun d (k : ℤ) => hat w (((i d:ℝ)-o d) - (w:ℝ)*k))]
  exact Finset.prod_eq_one fun d _ => hat_sum hw N ((coord_le i o d).trans_lt h)

end StressTensor.Affine.Partition
end
