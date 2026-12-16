module

public import UniqueCFT.Lattice.Report.Collar.Variation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite record errors are invariant under integer shifts of all three
sets. The proof only uses critical-state translation of cylinder tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Grid

variable {X A : Finset Site} (ν : CriticalState) (d : Site)

def shiftPattern (X : Finset Site) : Pattern X ≃ Pattern (translate d X) where
  toFun x i := x ⟨i.val - d, mem_translate.mp i.property⟩
  invFun x i := x ⟨i.val + d, add_mem_translate.mpr i.property⟩
  left_inv x := by
    funext i
    exact congrArg x (Subtype.ext (add_sub_cancel_right _ _))
  right_inv x := by
    funext i
    exact congrArg x (Subtype.ext (sub_add_cancel _ _))

private lemma real_shift (S : Finset Site) (T : Set SpinConfiguration)
    (hm : MeasurableSet T) (h : ∀ σ τ : SpinConfiguration, (∀ i ∈ S, σ i = τ i) → (σ ∈ T ↔ τ ∈ T)) :
    ν.val.toMeasure.real ((fun σ : SpinConfiguration => fun i => σ (i + d)) ⁻¹' T) =
      ν.val.toMeasure.real T := by
  have hl : SpinLocal S (T.indicator (1 : SpinConfiguration → ℝ)) := by
    intro σ τ he
    by_cases hσ : σ ∈ T
    · exact (Set.indicator_of_mem hσ _).trans (Set.indicator_of_mem ((h σ τ he).mp hσ) (1 : SpinConfiguration → ℝ)).symm
    exact (Set.indicator_of_notMem hσ _).trans
      (Set.indicator_of_notMem (mt (h σ τ he).mpr hσ) _).symm
  have hs := hl.integral_translate ν d
  have hx : Measurable (fun σ : SpinConfiguration => fun i => σ (i + d)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [show shiftReading d (T.indicator (1 : SpinConfiguration → ℝ)) =
        ((fun σ : SpinConfiguration => fun i => σ (i + d)) ⁻¹' T).indicator
          (1 : SpinConfiguration → ℝ) by
      funext σ
      let v : SpinConfiguration → SpinConfiguration := fun σ i => σ (i + d)
      change T.indicator (1 : SpinConfiguration → ℝ) (v σ) = (v ⁻¹' T).indicator 1 σ
      by_cases hσ : v σ ∈ T
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (show σ ∈ v ⁻¹' T from hσ)]
        rfl
      rw [Set.indicator_of_notMem hσ,
        Set.indicator_of_notMem (show σ ∉ v ⁻¹' T from hσ)],
    integral_indicator_one (hm.preimage hx), integral_indicator_one hm] at hs
  exact hs

lemma shift_cylinder (x : Pattern X) :
    cylinder (shiftPattern d X x) =
      (fun σ : SpinConfiguration => fun i => σ (i + d)) ⁻¹' cylinder x := by
  ext σ
  change readPattern (translate d X) σ = shiftPattern d X x ↔ _
  rw [← Equiv.symm_apply_eq]
  rfl

private lemma cyl_eq (x : Pattern X) (σ τ : SpinConfiguration)
    (h : ∀ i ∈ X, σ i = τ i) : σ ∈ cylinder x ↔ τ ∈ cylinder x := by
  have he : readPattern X σ = readPattern X τ := funext fun i => h _ i.property
  change readPattern X σ = x ↔ readPattern X τ = x
  rw [he]

lemma cond_translate (x : Pattern X) (a : Pattern A) :
    cond ν.val (shiftPattern d X x) (shiftPattern d A a) = cond ν.val x a := by
  simp only [cond, pair, shift_cylinder, ← Set.preimage_inter]
  rw [real_shift ν d A _ (measurableSet_cylinder a) (cyl_eq a),
    real_shift ν d (X ∪ A) _ ((measurableSet_cylinder x).inter (measurableSet_cylinder a))
      (fun σ τ h => and_congr (cyl_eq x σ τ (fun _ hx => h _ (Finset.mem_union_left _ hx)))
        (cyl_eq a σ τ (fun _ ha => h _ (Finset.mem_union_right _ ha))))]

lemma pred_translate (x : Pattern X) (A : Finset Site) :
    pred ν.val (shiftPattern d X x) (translate d A) = shiftReading d (pred ν.val x A) := by
  funext σ
  let a := readPattern A (fun i => σ (i + d))
  have ha : readPattern (translate d A) σ = shiftPattern d A a := by
    rw [← Equiv.symm_apply_eq]
    rfl
  unfold shiftReading pred
  rw [ha, cond_translate]

lemma variationOf_translate (X A B : Finset Site) :
    variationOf ν.val (translate d X) (translate d A) (translate d B) =
      variationOf ν.val X A B := by
  unfold variationOf
  rw [← Equiv.sum_comp (shiftPattern d X)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pred_translate, pred_translate]
  have hl := (((pred_local ν.val x B).mono (Finset.subset_union_left (s₂ := A))).sub
    ((pred_local ν.val x A).mono Finset.subset_union_right)).abs
  exact hl.integral_translate ν d

theorem loss_translate (X A B : Finset Site) :
    loss ν.val (translate d X) (translate d A) (translate d B) = loss ν.val X A B := by
  have ht : translate d A ∪ translate d B = translate d (A ∪ B) := by
    ext i
    simp [mem_translate]
  rw [loss, loss, ht, variationOf_translate]

end UniqueCFT.Report.Collar
end
