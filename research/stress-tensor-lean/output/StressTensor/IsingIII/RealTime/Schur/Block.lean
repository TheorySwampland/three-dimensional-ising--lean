module

public import StressTensor.IsingIII.RealTime.Schur.Main
public import StressTensor.IsingIII.RealTime.Band.Resolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reconstruction from homogeneous energy blocks. A fixed row or column
converges in operator norm. For vectors of finite weighted square sum,
the outer series converges by orthogonality and has the specified rows
as its spectral projections. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : ℕ → ℕ → E →L[ℂ] E}
    {K L : ℕ → ℝ} {x y : E}

/-- Physical spectral supports and quantitative estimates of the individual blocks. -/
structure Controlled (U : OneParameterUnitaryGroup E) (A : ℕ → ℕ → E →L[ℂ] E)
    (K : ℕ → ℝ) : Prop where
  nonneg : ∀ N, 0 ≤ K N
  output : ∀ i l x, A i l x ∈ Band.space U i
  input : ∀ i l x, A i l (Band.proj U l x) = A i l x
  bound : ∀ N i l, ‖A i l‖ ≤ K N * growth i l / gap i l ^ N

def reconstruct (A : ℕ → ℕ → E →L[ℂ] E) (x : E) : E :=
  ∑' i, ∑' l, A i l x

def rowOp (A : ℕ → ℕ → E →L[ℂ] E) (i : ℕ) : E →L[ℂ] E := ∑' l, A i l

def colOp (A : ℕ → ℕ → E →L[ℂ] E) (l : ℕ) : E →L[ℂ] E := ∑' i, A i l

theorem growth_comm (i l : ℕ) : growth i l = growth l i := by
  rw [growth, growth, add_right_comm]

private theorem gap_five (i l : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    c * growth i l / gap i l ^ 5 ≤ (8 * c * weight 3 l) * kernel i l := by
  have h := weighted 0 i l
  rw [show weight 0 i = 1 from pow_zero _, one_mul] at h
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  unfold kernel
  ring

namespace Controlled

variable (hA : Controlled U A K)

include hA

theorem apply_bound (N i l : ℕ) (x : E) :
    ‖A i l x‖ ≤ K N * growth i l / gap i l ^ N * ‖Band.proj U l x‖ := by
  rw [← hA.input i l x]
  exact (A i l).le_of_opNorm_le (hA.bound N i l) (Band.proj U l x)

theorem col_bound (i l : ℕ) :
    ‖A i l‖ ≤ (8 * K 5 * weight 3 l) * kernel i l :=
  (hA.bound 5 i l).trans (gap_five i l (hA.nonneg _))

theorem row_bound (i l : ℕ) :
    ‖A i l‖ ≤ (8 * K 5 * weight 3 i) * kernel i l := by
  refine (hA.bound 5 i l).trans ?_
  rw [growth_comm, gap_comm, kernel_comm]
  exact gap_five l i (hA.nonneg _)

theorem row_norm (i : ℕ) : Summable (fun l => ‖A i l‖) :=
  ((row i).1.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (hA.row_bound i)

theorem col_norm (l : ℕ) : Summable (fun i => ‖A i l‖) :=
  ((col l).1.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hA.col_bound i l)

theorem row_operator (i : ℕ) : HasSum (A i) (rowOp A i) :=
  (hA.row_norm i).of_norm.hasSum

theorem col_operator (l : ℕ) : HasSum (fun i => A i l) (colOp A l) :=
  (hA.col_norm l).of_norm.hasSum

theorem row_apply (i : ℕ) (x : E) : HasSum (fun l => A i l x) (rowOp A i x) :=
  (ContinuousLinearMap.apply ℂ E x).hasSum (hA.row_operator i)

theorem col_apply (l : ℕ) (x : E) : HasSum (fun i => A i l x) (colOp A l x) :=
  (ContinuousLinearMap.apply ℂ E x).hasSum (hA.col_operator l)

theorem row_absolute (i : ℕ) (x : E) : Summable (fun l => ‖A i l x‖) :=
  ((hA.row_norm i).mul_right ‖x‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun l => (A i l).le_opNorm x)

theorem row_mem (i : ℕ) (x : E) : (∑' l, A i l x) ∈ Band.space U i :=
  (Band.closed_space U i).mem_of_tendsto
    (hA.row_apply i x).summable.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ => (Band.space U i).sum_mem (fun l _ => hA.output i l x))

/-- A cutoff on the input side recovers the norm-convergent column. -/
theorem column (l : ℕ) (x : E) : reconstruct A (Band.proj U l x) = colOp A l x := by
  rw [reconstruct, ← (hA.col_apply l x).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [tsum_eq_single l, hA.input]
  intro j hj
  rw [← hA.input i j, Band.proj_of_ne hj (Band.proj_mem U l x), map_zero]

theorem block_eq (i l : ℕ) (x : E) :
    Band.proj U i (reconstruct A (Band.proj U l x)) = A i l x := by
  rw [hA.column, ← (hA.col_apply l x).tsum_eq,
    ContinuousLinearMap.map_tsum _ (hA.col_apply l x).summable, tsum_eq_single i,
    Band.proj_eq_self (hA.output i l x)]
  exact fun j hj => Band.proj_of_ne hj.symm (hA.output j l x)

/-- No smoothness assumption on the input is required at a fixed order. -/
theorem weighted_rows (m : ℕ)
    (hx : Summable (fun l => (weight (m + 3) l * ‖Band.proj U l x‖)^2)) :
    Summable (fun i => (weight m i * ‖∑' l, A i l x‖)^2) ∧
      (∑' i, (weight m i * ‖∑' l, A i l x‖)^2) ≤
        (cost * K (m + 5))^2 * ∑' l, (weight (m + 3) l * ‖Band.proj U l x‖)^2 :=
  (Schur.output (F := fun i l => A i l x) (hA.nonneg (m + 5)) (fun _ => norm_nonneg _) hx
    (fun i l => hA.apply_bound (m + 5) i l x)).2

theorem sum_of_weight {m : ℕ}
    (hx : Summable (fun l => (weight (m + 3) l * ‖Band.proj U l x‖)^2)) :
    HasSum (fun i => ∑' l, A i l x) (reconstruct A x) := by
  apply Summable.hasSum
  refine (Band.summable_iff (fun i => hA.row_mem i x)).mpr ?_
  refine (hA.weighted_rows m hx).1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (weight_one_le m i)) _

theorem project_of_weight {m : ℕ}
    (hx : Summable (fun l => (weight (m + 3) l * ‖Band.proj U l x‖)^2)) (i : ℕ) :
    Band.proj U i (reconstruct A x) = ∑' l, A i l x := by
  rw [reconstruct, ContinuousLinearMap.map_tsum _ (hA.sum_of_weight hx).summable,
    tsum_eq_single i, Band.proj_eq_self (hA.row_mem i x)]
  exact fun j hj => Band.proj_of_ne hj.symm (hA.row_mem j x)

theorem weighted_output (m : ℕ)
    (hx : Summable (fun l => (weight (m + 3) l * ‖Band.proj U l x‖)^2)) :
    Summable (fun i => (weight m i * ‖Band.proj U i (reconstruct A x)‖)^2) ∧
      (∑' i, (weight m i * ‖Band.proj U i (reconstruct A x)‖)^2) ≤
        (cost * K (m + 5))^2 * ∑' l, (weight (m + 3) l * ‖Band.proj U l x‖)^2 := by
  simp_rw [hA.project_of_weight hx]
  exact hA.weighted_rows m hx

end Controlled
end StressTensor.IsingIII.RealTime.Schur
end
