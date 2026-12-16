module

public import UniqueCFT.Lattice.Report.Null.Field
public import UniqueCFT.Lattice.Report.Projection.Shift
public import UniqueCFT.Lattice.Report.Local

/-! The finite-field average is independent of the enlarged table or
of letters outside the actual support. Translations of the table and
of the field give the same observation pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Lift
open scoped Classical

variable {A : Type} [Fintype A] {S T : Finset Site} {f : (Site → A) → ℝ}

theorem reading_integral [MeasurableSpace A] [MeasurableSingletonClass A]
    (K : Kernel A) (a : A) (hf : Reads S f) (X : TemperedField) :
    reading K a S f X = ∫ x, f x ∂Measure.infinitePi
      (fun j : Site => (K (Coupling.shift (latticePoint 1 j) X)).measure) := by
  let g := fun z : ↥S → A => f (Update.fill S a z)
  have he : (fun x => g (S.restrict x)) = f := by
    funext x
    exact hf _ _ (fun i hi => by simp [Update.fill,hi])
  rw [reading_mean]
  change (fieldLaw K S X).mean g = _
  conv_rhs => rw [←he]
  rw [integral_restrict_infinitePi (X := fun _ : Site => A) (s := S) _
    (measurable_of_finite g).aestronglyMeasurable,← Law.array_measure,Law.integral_eq_mean]
  rfl

theorem reading_eq_of_subset (K : Kernel A) (a : A) (h : S ⊆ T) (hf : Reads S f)
    (X : TemperedField) : reading K a T f X = reading K a S f X := by
  let _ : MeasurableSpace A := ⊤
  have ht : Reads T f := fun _ _ he => hf _ _ (fun i hi => he i (h hi))
  rw [reading_integral K a ht,reading_integral K a hf]

private def relabel (A : Type) (S : Finset Site) (i : Site) :
    (↥(Projection.move i S) → A) ≃ (↥S → A) where
  toFun x j := x ⟨i+j.val,Finset.mem_image_of_mem _ j.property⟩
  invFun y k := y ⟨-i+k.val,by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp k.property
    rwa [←he,neg_add_cancel_left]⟩
  left_inv x := funext fun k => congrArg x (Subtype.ext (add_neg_cancel_left _ _))
  right_inv y := funext fun j => congrArg y (Subtype.ext (neg_add_cancel_left _ _))

omit [Fintype A] in
private theorem shift_fill (a : A) (i : Site) (S : Finset Site)
    (x : ↥(Projection.move i S) → A) :
    Projection.shift i (Update.fill (Projection.move i S) a x) =
      Update.fill S a (relabel A S i x) := by
  funext j
  rw [Projection.shift]
  have h : i+j ∈ Projection.move i S ↔ j ∈ S := by
    rw [Projection.move,Finset.mem_image]
    simp
  by_cases hj : j ∈ S
  · rw [Update.fill,Update.fill,dite_eq_left (h.mpr hj),dite_eq_left hj]
    rfl
  rw [Update.fill,Update.fill,dite_eq_right (mt h.mp hj),dite_eq_right hj]

theorem reading_shift (K : Kernel A) (a : A) (S : Finset Site) (f : (Site → A) → ℝ)
    (i : Site) (X : TemperedField) :
    reading K a (Projection.move i S) (f ∘ Projection.shift i) X =
      reading K a S f (Coupling.shift (latticePoint 1 i) X) := by
  rw [reading,reading,← Equiv.sum_comp (relabel A S i)]
  exact Finset.sum_congr rfl fun z _ => by rw [Projection.record_move,Function.comp_apply,shift_fill]

end UniqueCFT.Report.Null
end
