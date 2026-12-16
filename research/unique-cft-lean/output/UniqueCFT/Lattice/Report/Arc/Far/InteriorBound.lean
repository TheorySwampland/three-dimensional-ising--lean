module

public import UniqueCFT.Lattice.Report.Arc.Far.Bounds
public import UniqueCFT.Lattice.Report.Arc.Separation.Rows
import Mathlib.Tactic.Ring

/-! Total seminorm growth of a product with one translated leg. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

theorem total_add_le (p : ℕ) (X Y : Local B Y) :
    total p (X+Y) ≤ total p X + total p Y := by
  simp only [total,map_add,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => map_add_le_add _ _ _

theorem total_sum_le {ι : Type*} (p : ℕ) (s : Finset ι) (F : ι → Local B Y) :
    total p (∑ i ∈ s, F i) ≤ ∑ i ∈ s, total p (F i) := by
  induction s using Finset.induction with
  | empty => simp [total]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (total_add_le _ _ _).trans (add_le_add le_rfl ih)

theorem total_smul (p : ℕ) (r : ℝ) (X : Local B Y) :
    total p (r • X) = |r| * total p X := by
  simp only [total,map_smul,map_smul_eq_mul,Real.norm_eq_abs,Finset.mul_sum]

theorem total_shift_product (p : ℕ) (X V : Local B Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Site,
      total p (prod B Y X (shiftA B Y z V)) ≤ C * (1+(latticeRadius z:ℝ))^p := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let U i := coefficient (e.coord i) X
  let W i j := coefficient ((e.coord j).comp (LinearMap.mulLeft ℝ (e i))) V
  let C i j := 2*gauge p (U i)*(2*gauge p (W i j))
  have hc (i j : I) : 0 ≤ C i j :=
    mul_nonneg (mul_nonneg zero_le_two (apply_nonneg _ _))
      (mul_nonneg zero_le_two (apply_nonneg _ _))
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hc i j,fun z => ?_⟩
  let F := fun i => prod B Y (e i ⊗ₜ[ℝ] U i) (shiftA B Y z V)
  have he : prod B Y X (shiftA B Y z V) = ∑ i, F i := by
    simp only [F,U,←LinearMap.sum_apply,←map_sum,reassemble]
  rw [he,Finset.sum_mul]
  refine (total_sum_le p _ F).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [total,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold F
  rw [Separation.Scale.prod_coefficient,shiftA,coefficient_baseChange]
  refine (gauge_prodReal p _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (shiftMap_bound z (W i j) p)
    (mul_nonneg zero_le_two (apply_nonneg _ _))).trans_eq ?_
  change 2*gauge p (U i)*(2*(1+(latticeRadius z:ℝ))^p*gauge p (W i j)) = _
  unfold C
  ring

end UniqueCFT.Report.Arc.Far
end
