module

public import UniqueCFT.Lattice.PlaneRecordChart
public import UniqueCFT.Lattice.Strip.Window.RecordEquiv
public import UniqueCFT.Lattice.Strip.Window.ResampleLimit

/-! Regrouping the measured labels changes neither the retained
projection nor the original conditional amplitude in the denominator.
Only the choice of reference law may see the register. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Update

open Entropy Kosaki MeasureTheory Transfer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

variable {A B W U S L I R : Type*} [Fintype A] [Fintype B]
    {T : A → B → ℝ} {v : FiberSpace W U} (k : U ≃ S × L) (e : W ≃ I × R)
    (C : VacuumChart T v)

theorem label_retained (a : A) (b : B) :
    retained (retainLabel e L) (labelChart k C) a b = (moveLabel k).symm (retained e C a b) :=
  rfl

theorem label_amplitude (v : FiberSpace W U) (d : R × U) (i : I) :
    amplitude (retainLabel e L) (labelVacuum k v) ((moveLabel k).symm d) i =
      amplitude e v d i := by
  change v (e.symm (i, d.1)) (k.symm (k d.2)) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable [Fintype I]

theorem label_correction (p : R × L → I → ℝ) (a : A) (b : B) :
    correction (retainLabel e L) p (labelChart k C) a b =
      correction e (fun r => p (r,(k (C.e.symm (a,b)).2).2)) C a b := by
  simp only [correction, labelChart_symm, label_retained, scale, label_amplitude]
  simp only [labelVacuum, Fiber.vector, PiLp.toLp_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  rfl

variable [Fintype R] [Fintype U] [Fintype L] [Fintype S]
    [MeasurableSpace R] [MeasurableSpace U] [MeasurableSpace L] [MeasurableSpace S]
    [MeasurableSingletonClass R] [MeasurableSingletonClass U]
    [MeasurableSingletonClass L] [MeasurableSingletonClass S] (D : Draw μ T)

omit [Fintype I] in
theorem label_retainedSpace :
    retainedSpace (retainLabel e L) (labelChart k C) D = retainedSpace e C D := by
  refine recordSpace_equiv _ _ (moveLabel k) (fun ω => ?_)
  rw [label_retained, Equiv.apply_symm_apply]

end UniqueCFT.StripWindow.Update
end
