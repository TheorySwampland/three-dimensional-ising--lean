module

public import UniqueCFT.Analysis.Normal.Part
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complexify a scalar multilinear form one argument at a time.
Each step costs at most twice the norm of the real projection.
The construction agrees exactly on tuples in the real slice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Complex

variable {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (π : E →L[ℝ] X) {n : ℕ}

abbrev RealForm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :=
  X [×n]→L[ℝ] ℝ

abbrev ComplexForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  E [×n]→L[ℂ] ℂ

def firstSlot (L : RealForm X n →L[ℝ] ComplexForm E n)
    (A : RealForm X (n+1)) : ComplexForm E (n+1) :=
  ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin (n+1) => E)
    (complexPart (L.comp (A.curryLeft.comp π)))

theorem firstSlot_add (L : RealForm X n →L[ℝ] ComplexForm E n)
    (A B : RealForm X (n+1)) :
    firstSlot π L (A+B) = firstSlot π L A + firstSlot π L B := by
  have he : L.comp ((A+B).curryLeft.comp π) =
      L.comp (A.curryLeft.comp π) + L.comp (B.curryLeft.comp π) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply,add_apply]
    rw [← L.map_add]
    apply congrArg L
    ext1 v
    rfl
  rw [firstSlot,he,complexPart_add]
  ext1 v
  rfl

theorem firstSlot_smul (L : RealForm X n →L[ℝ] ComplexForm E n)
    (c : ℝ) (A : RealForm X (n+1)) :
    firstSlot π L (c • A) = c • firstSlot π L A := by
  have he : L.comp ((c • A).curryLeft.comp π) = c • L.comp (A.curryLeft.comp π) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply,smul_apply]
    rw [← L.map_smul]
    apply congrArg L
    ext1 v
    rfl
  rw [firstSlot,he,complexPart_smul]
  ext1 v
  rfl

theorem firstSlot_bound (L : RealForm X n →L[ℝ] ComplexForm E n)
    (hL : ‖L‖ ≤ (2*‖π‖)^n) (A : RealForm X (n+1)) :
    ‖firstSlot π L A‖ ≤ (2*‖π‖)^(n+1) * ‖A‖ := by
  rw [firstSlot,ContinuousLinearMap.uncurryLeft_norm]
  refine (complexPart_norm _).trans
    ((mul_le_mul_of_nonneg_left ((L.opNorm_comp_le _).trans (mul_le_mul hL
      (A.curryLeft.opNorm_comp_le π) (norm_nonneg _) (by positivity))) zero_le_two).trans_eq ?_)
  rw [ContinuousMultilinearMap.curryLeft_norm,pow_succ]
  ring

theorem extend_form (n : ℕ) :
    ∃ L : RealForm X n →L[ℝ] ComplexForm E n, ‖L‖ ≤ (2*‖π‖)^n ∧
      ∀ (A : RealForm X n) (v : Fin n → E), (∀ i, π (I • v i) = 0) →
        L A v = A (π ∘ v) := by
  induction n with
  | zero =>
    let L : RealForm X 0 →L[ℝ] ComplexForm E 0 :=
      ((continuousMultilinearCurryFin0 ℂ E ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
        |>.restrictScalars ℝ).comp
        (ofRealCLM.comp (continuousMultilinearCurryFin0 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨L,?_,fun A v _ => ?_⟩
    · rw [pow_zero]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
      change ‖ContinuousMultilinearMap.uncurry0 ℂ E (A.curry0 : ℂ)‖ ≤ _
      rw [ContinuousMultilinearMap.uncurry0_norm,norm_real,ContinuousMultilinearMap.curry0_norm,
        one_mul]
    rw [show π ∘ v = 0 from Subsingleton.elim _ _]
    rfl
  | succ n ih =>
    obtain ⟨L,hL,hv⟩ := ih
    let T : RealForm X (n+1) →ₗ[ℝ] ComplexForm E (n+1) :=
      ⟨⟨firstSlot π L,firstSlot_add π L⟩,firstSlot_smul π L⟩
    have ht := firstSlot_bound π L hL
    refine ⟨T.mkContinuous _ ht,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ht,?_⟩
    intro A v he
    change firstSlot π L A v = _
    rw [firstSlot,ContinuousLinearMap.uncurryLeft_apply,complexPart_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,
      map_zero,map_zero,smul_zero,sub_zero,hv _ (Fin.tail v) (fun i => he i.succ),
      ContinuousMultilinearMap.curryLeft_apply]
    have hh : Fin.cons (π (v 0)) (π ∘ Fin.tail v) = π ∘ v := @Fin.cons_self_tail n (fun _ => X) (π ∘ v)
    rw [hh]

end UniqueCFT.NormalFamily
end
