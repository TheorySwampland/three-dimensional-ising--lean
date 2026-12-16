module

public import UniqueCFT.Analysis.Quadrature.Cube
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-! The half-open unit cube and its translates by the integer
lattice unfold every integrable Banach-valued function on ℝ³. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open MeasureTheory Set

abbrev Index := Fin 3 → ℤ

def castIndex : Index →+ Point where
  toFun z i := (z i : ℝ)
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

@[simp] theorem castIndex_apply (z : Index) (i : Fin 3) : castIndex z i = (z i : ℝ) := rfl

def cell : Set Point := Set.pi univ (fun _ => Ico (0:ℝ) 1)

theorem measurable_cell : MeasurableSet cell := MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cell : volume cell = 1 := by
  rw [cell,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem norm_cell {x : Point} (hx : x ∈ cell) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hi := hx i (mem_univ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hi.1]
  exact hi.2.le

theorem castIndex_injective : Function.Injective castIndex := by
  intro u v h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

private def equiv : Index ≃ castIndex.range :=
  (AddMonoidHom.ofInjective castIndex_injective).toEquiv

private instance : Countable castIndex.range := Countable.of_equiv Index equiv

theorem shift_cell (x : Point) (z : Index) :
    castIndex z + x ∈ cell ↔ z = fun i => -⌊x i⌋ := by
  rw [cell,Set.mem_pi]
  simp only [mem_univ,forall_true_left,← Int.floor_eq_zero_iff,Pi.add_apply,castIndex_apply,
    Int.floor_intCast_add,add_eq_zero_iff_eq_neg,funext_iff]

private theorem fundamental : IsAddFundamentalDomain castIndex.range cell volume := by
  apply IsAddFundamentalDomain.mk' measurable_cell.nullMeasurableSet
  intro x
  refine ⟨equiv (fun i => -⌊x i⌋),(shift_cell x _).mpr rfl,?_⟩
  intro z
  obtain ⟨i,rfl⟩ := equiv.surjective z
  exact fun hi => congrArg equiv ((shift_cell x i).mp hi)

theorem integral_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Integrable f) :
    (∫ x, f x) = ∑' z : Index, ∫ x in cell, f (castIndex z + x) := by
  rw [fundamental.integral_eq_tsum'' f hf,← equiv.tsum_eq]
  rfl

end UniqueCFT.Rigidity.Quadrature
end
