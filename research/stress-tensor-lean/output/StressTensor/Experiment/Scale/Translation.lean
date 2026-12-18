module

public import UniqueCFT.Lattice.PlaneTranslation
public import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Translation invariance of the entire spin law. Passing from the
known cylinder probabilities to the projective limit allows magnetic
experiments on Schwartz tests with infinite lattice support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Scale

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing (shiftReading)

def translateSpin (o : Site) : SpinConfiguration ≃ᵐ SpinConfiguration where
  toFun σ x := σ (x+o)
  invFun σ x := σ (x + -o)
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp
  measurable_toFun := Measurable.of_eval fun _ => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ => measurable_pi_apply _

theorem translateSpin_preserving (ν : CriticalState) (o : Site) :
    MeasurePreserving (translateSpin o) ν.val.toMeasure ν.val.toMeasure := by
  classical
  let P (I : Finset Site) := ν.val.toMeasure.map (fun σ i => σ (i : ↥I).val)
  have h : IsProjectiveLimit (α := fun _ : Site => Bool) ν.val.toMeasure P :=
    fun _ => rfl
  refine ⟨(translateSpin o).measurable, IsProjectiveLimit.unique ?_ h⟩
  intro I
  have hm : Measurable (I.restrict (π := fun _ => Bool)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold P
  rw [Measure.map_map hm (translateSpin o).measurable]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (hm.comp (translateSpin o).measurable) (measurableSet_singleton x),
    Measure.map_apply (show Measurable (fun (σ : SpinConfiguration) (i : ↥I) => σ i.val)
      from hm) (measurableSet_singleton x)]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (UniqueCFT.critical_cylinder_translate ν (fun i : ↥I => i.val) o x)

theorem integral_translate (ν : CriticalState) (o : Site) (F : SpinConfiguration → ℝ) :
    (∫ σ, shiftReading o F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure :=
  (translateSpin_preserving ν o).integral_comp' F

end StressTensor.Experiment.Scale
end
