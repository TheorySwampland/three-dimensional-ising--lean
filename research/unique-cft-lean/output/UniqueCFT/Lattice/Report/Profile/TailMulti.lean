module

public import UniqueCFT.Lattice.Report.Arc.Far.Tail
public import UniqueCFT.Analysis.Rigidity.Profile.MultiTest
import Mathlib.Tactic.Positivity

/-! A finite-dimensional multilinear tail bound can be checked
after fixing all input vectors and one real output coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Rigidity.Profile Separation
open scoped Classical

variable {α ι τ E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {d : ℝ} {s : Scale α}

theorem Tail.finite {u : τ → α → Site → E} {v : α → Site → F}
    [Fintype τ] (c : τ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hu : ∀ j, Tail s d (u j))
    (hv : ∀ i z, ‖v i z‖ ≤ ∑ j, c j * ‖u j i z‖) :
    Tail s d v := by
  let g := fun j i z => c j * ‖u j i z‖
  have hh (j) : Tail s d (g j) := by
    refine (hu j).bound (hc j) fun i z => ?_
    exact (Real.norm_of_nonneg (mul_nonneg (hc j) (norm_nonneg _))).le
  refine (Tail.sum (S := Finset.univ) fun j _ => hh j).bound zero_le_one fun i z => ?_
  rw [one_mul,Real.norm_eq_abs]
  exact (hv i z).trans (le_abs_self _)

theorem Tail.scalar [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : α → Site → E}
    (h : ∀ l : E →ₗ[ℝ] ℝ, Tail s d (fun i z => l (u i z))) : Tail s d u := by
  let b := Module.finBasis ℝ E
  refine Tail.finite (u := fun j i z => b.coord j (u i z)) (fun j => ‖b j‖)
    (fun j => norm_nonneg _) (fun j => h (b.coord j)) fun i z => ?_
  conv_lhs => rw [← b.sum_repr (u i z)]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [norm_smul,mul_comm]
  rfl

variable [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxSize 4096 in
theorem Tail.multi {u : α → Site → ContinuousMultilinearMap ℝ V E}
    (h : ∀ v : ∀ i, V i, ∀ l : E →ₗ[ℝ] ℝ, Tail s d (fun i z => l (u i z v))) :
    Tail s d u :=
  Tail.finite (u := fun j i z => u i z (tuplePoint j)) tupleCost tupleCost_nonneg
    (fun j => Tail.scalar (h (tuplePoint j))) (fun _ _ => multi_bound _)

end UniqueCFT.Report.Arc.Far
end
