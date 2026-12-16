module

public import UniqueCFT.Analysis.Rigidity.Profile.Late
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic.Positivity

/-! Basis tuples give a finite set of probes for the operator norm
of a multilinear table. This applies to a different label space at
each insertion, without choosing any norm on a tensor product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι τ κ Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev BasisTuple (V : ι → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] :=
  ∀ i, Fin (Module.finrank ℝ (V i))

def tuplePoint (r : BasisTuple V) : ∀ i, V i := fun i => Module.finBasis ℝ (V i) (r i)

def tupleCost (r : BasisTuple V) : ℝ :=
  ∏ i, ‖((Module.finBasis ℝ (V i)).coord (r i)).toContinuousLinearMap‖

omit [DecidableEq ι] in
theorem tupleCost_nonneg (r : BasisTuple V) : 0 ≤ tupleCost r :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem multi_bound (P : ContinuousMultilinearMap ℝ V Z) :
    ‖P‖ ≤ ∑ r : BasisTuple V, tupleCost r * ‖P (tuplePoint r)‖ := by
  let b := fun i => Module.finBasis ℝ (V i)
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun r _ => mul_nonneg (tupleCost_nonneg r) (norm_nonneg _))
  intro v
  have hv : v = fun i => ∑ j, (b i).coord j (v i) • b i j :=
    funext fun i => ((b i).sum_repr (v i)).symm
  conv_lhs => rw [hv, P.map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro r _
  rw [P.map_smul_univ (fun i => (b i).coord (r i) (v i)) (fun i => b i (r i)),norm_smul]
  rw [mul_right_comm (tupleCost r),tupleCost,←Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (((b i).coord (r i)).toContinuousLinearMap).le_opNorm _)

theorem Tested.of_multi {δ : Gap κ} {p : τ → ℕ}
    {G : τ → Grid κ → ContinuousMultilinearMap ℝ V Z}
    (h : ∀ v, Tested δ p (fun t z => G t z v)) :
    Tested (V := ContinuousMultilinearMap ℝ V Z) δ p G :=
  Tested.assemble (G := fun r t z => G t z (tuplePoint r)) (tupleCost (V := V)) tupleCost_nonneg
    (fun r => h (tuplePoint r)) (fun _ _ => multi_bound _)

theorem Late.of_multi {p : τ → Grid κ → ℝ}
    {G : τ → ℕ → Grid κ → ContinuousMultilinearMap ℝ V Z}
    (h : ∀ v, Late p (fun t n z => G t n z v)) :
    Late (V := ContinuousMultilinearMap ℝ V Z) p G :=
  Late.assemble (G := fun r t n z => G t n z (tuplePoint r)) (tupleCost (V := V)) tupleCost_nonneg
    (fun r => h (tuplePoint r)) (fun _ _ _ => multi_bound _)

end UniqueCFT.Rigidity.Profile
end
