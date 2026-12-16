module

public import UniqueCFT.Lattice.Report.Null.Order.Correction
public import UniqueCFT.Lattice.Report.Null.Rows

/-! Remove a finite packet of ideal-valued discrepancies. On inputs
whose lifted low markers vanish, the corrected input belongs
coefficient by coefficient to the real low-mode kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open TensorProduct
open scoped Classical TensorProduct

variable {A E : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    [AddCommGroup E] [Module ℝ E] {ι : Type} {H : ι → Type}
    [∀ e, AddCommGroup (H e)] [∀ e, Module ℝ (H e)]
    (m : ∀ e, E →ₗ[ℝ] H e) (U : ∀ e, H e →ₗ[ℝ] E)
    (L : ∀ e, A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] H e) (s : Finset ι)

def lowSpace : Submodule ℝ E := ⨅ e ∈ s, LinearMap.ker (m e)

def adjust : Module.End A (A ⊗[ℝ] E) :=
  LinearMap.id + ∑ e ∈ s, ((U e).baseChange A).comp (L e - (m e).baseChange A)

theorem adjust_small (hb : ∀ e, B.Small 1 (L e - (m e).baseChange A)) :
    B.Small 1 (adjust m U L s - LinearMap.id) := by
  intro x
  rw [adjust,LinearMap.sub_apply,LinearMap.add_apply,add_sub_cancel_left,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun e _ => B.push ((U e).baseChange A) (hb e x)

theorem adjust_mem (hd : ∀ e y, m e (U e y) = y)
    (hu : ∀ e f, e ≠ f → ∀ y, m e (U f y) = 0)
    (x : A ⊗[ℝ] E) (h : ∀ e ∈ s, L e x = 0) (l : A →ₗ[ℝ] ℝ) :
    coefficient l (adjust m U L s x) ∈ lowSpace m s := by
  simp only [lowSpace,Submodule.mem_iInf,LinearMap.mem_ker]
  intro e he
  simp only [adjust,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,map_add,map_sum,coefficient_baseChange]
  rw [Finset.sum_eq_single_of_mem e he (fun f _ hf => hu e f hf.symm _),hd,
    LinearMap.sub_apply,h e he,zero_sub,map_neg,coefficient_baseChange,add_neg_cancel]

variable [TopologicalSpace E] [∀ e, FiniteDimensional ℝ (H e)]

theorem lowSpace_closed (hb : ∀ e, B.Small 1 (L e - (m e).baseChange A))
    (hl : ∀ e, ScalarRead (L e)) : IsClosed (lowSpace m s : Set E) := by
  simp only [lowSpace,Submodule.coe_iInf]
  exact isClosed_iInter fun e => isClosed_iInter fun _ => real_closed (hb e) (hl e)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem adjust_rows (hb : ∀ e, B.Small 1 (L e - (m e).baseChange A))
    (hl : ∀ e, ScalarRead (L e)) : ContinuousRows (adjust m U L s) := by
  have hid : ContinuousRows (LinearMap.id : Module.End A (A ⊗[ℝ] E)) := by
    intro c l
    simp only [LinearMap.id_apply,coefficient_tmul]
    exact continuous_const.smul continuous_id
  apply hid.add
  intro c l
  simp only [LinearMap.sum_apply,map_sum]
  exact continuous_finsetSum _ fun e _ => defect_rows (hb e) (hl e) (U e) c l

end UniqueCFT.Report.Null.Truncation
end
