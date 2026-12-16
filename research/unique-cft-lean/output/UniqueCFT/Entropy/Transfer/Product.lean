module

public import UniqueCFT.Entropy.Transfer.Draw
public import UniqueCFT.Entropy.Transfer.Pattern
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-! Independent draws of the two endpoint patterns from the actual spin law. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory

variable {Ω A B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype A] [Fintype B]

omit [MeasurableSpace Ω] in
lemma atom_sum (x : Ω → A) (y : Ω → B) (F : A → B → ℝ) :
    (fun ω => F (x ω) (y ω)) = fun ω =>
      ∑ b, ∑ a, {w | x w = a ∧ y w = b}.indicator (fun _ => F a b) ω := by
  classical
  funext ω
  rw [Finset.sum_eq_single_of_mem (y ω) (Finset.mem_univ _) ?_]
  · simp [Set.indicator_apply]
  · intro b _ hb
    simp [Ne.symm hb]

def Draw.of_atoms [IsFiniteMeasure μ] {T : A → B → ℝ} (x : Ω → A) (y : Ω → B)
    (hm : ∀ a b, MeasurableSet {w | x w = a ∧ y w = b})
    (hp : ∀ a b, μ.real {w | x w = a ∧ y w = b} = row T a * col T b) :
    Draw μ T where
  left := x
  right := y
  measurable F := by
    rw [atom_sum x y F]
    exact Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun a _ =>
      measurable_const.indicator (hm a b)
  integral F := by
    rw [atom_sum x y F]
    have hi (a : A) (b : B) : Integrable
        ({w | x w = a ∧ y w = b}.indicator (fun _ => F a b)) μ :=
      (integrable_const _).indicator (hm a b)
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => hi a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => hi a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator_const _ (hm a b), hp, smul_eq_mul]
    ring

variable {ι : Type*} [DecidableEq ι]

/-- Two independent copies of a spin field, using arbitrary finite blocks. -/
def independent (ν : ProbabilityMeasure (ι → Bool)) (s t : Finset ι) :
    Draw (ν.toMeasure.prod ν.toMeasure) (pair ν s t) := by
  refine Draw.of_atoms (fun ω => readPattern s ω.1) (fun ω => readPattern t ω.2) ?_ ?_
  · intro a b
    exact (measurableSet_cylinder a).prod (measurableSet_cylinder b)
  · intro a b
    change (ν.toMeasure.prod ν.toMeasure).real (cylinder a ×ˢ cylinder b) = _
    rw [row_pair, col_pair, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl

end UniqueCFT.Entropy.Transfer
end
