module

public import UniqueCFT.Lattice.Report.ReverseBound
public import UniqueCFT.Lattice.Report.Stationary

/-! The law of a finite array of letters commutes with translation.
Both finite sets may be given by formulas, so the identification is
specified by a pointwise membership equivalence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open QFTModel.Ising3D MeasureTheory Mixing Instrument
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) {J K : Finset Site} {d : Site}

private def slide (A : Type) (h : ∀ j, j + d ∈ K ↔ j ∈ J) :
    (↥K → A) ≃ (↥J → A) where
  toFun x j := x ⟨j.val+d,(h j.val).mpr j.property⟩
  invFun y k := y ⟨k.val-d,(h _).mp (by rw [sub_add_cancel]; exact k.property)⟩
  left_inv x := funext fun k => congrArg x (Subtype.ext (sub_add_cancel k.val d))
  right_inv y := funext fun j => congrArg y (Subtype.ext (add_sub_cancel_right j.val d))

private theorem slide_fill {A : Type} (h : ∀ j, j + d ∈ K ↔ j ∈ J) (a : A)
    (x : ↥K → A) :
    Update.fill J a (slide A h x) = Projection.shift d (Update.fill K a x) := by
  funext j
  rw [Projection.shift,add_comm d]
  by_cases hj : j ∈ J
  · rw [Update.fill,Update.fill,dite_eq_left hj,dite_eq_left ((h j).mpr hj)]
    rfl
  · rw [Update.fill,Update.fill,dite_eq_right hj,dite_eq_right (mt (h j).mp hj)]

private theorem image_eq (h : ∀ j, j + d ∈ K ↔ j ∈ J) :
    J.image (· + d) = K := by
  ext i
  refine Finset.mem_image.trans ⟨?_,?_⟩
  · rintro ⟨j,hj,rfl⟩
    exact (h j).mpr hj
  · intro hi
    exact ⟨i-d,(h _).mp (by rwa [sub_add_cancel]),sub_add_cancel _ _⟩

private theorem array_mass_integral (J : Finset Site) (x : Site → P.menu.A) :
    ((W.array J).law ν.val).mass (J.restrict x) =
      ∫ σ, likelihood W.copies J x σ ∂ν.val.toMeasure := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ =>
    Finset.prod_coe_sort J (fun j => ((W.copies j).kernel σ).mass (x j))

theorem array_mass_shift (h : ∀ j, j + d ∈ K ↔ j ∈ J) (x : Site → P.menu.A) :
    ((W.array K).law ν.val).mass (K.restrict x) =
      ((W.array J).law ν.val).mass (J.restrict (Projection.shift d x)) := by
  have he : likelihood W.copies K x =
      shiftReading (s • d) (likelihood W.copies J (Projection.shift d x)) := by
    funext σ
    rw [likelihood,← image_eq h,Finset.prod_image (fun _ _ _ _ hh => add_right_cancel hh)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [W.shift_copies]
    simp only [Projection.shift,add_comm d j]
  rw [array_mass_integral,array_mass_integral,he]
  exact (likelihood_local W.copies J _).integral_translate ν _

theorem array_mean_shift (h : ∀ j, j + d ∈ K ↔ j ∈ J) (a : P.menu.A)
    (f : (Site → P.menu.A) → ℝ) :
    ((W.array K).law ν.val).mean (fun x => f (Projection.shift d (Update.fill K a x))) =
      ((W.array J).law ν.val).mean (fun x => f (Update.fill J a x)) := by
  let e := slide P.menu.A h
  rw [Law.mean,Law.mean,←Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he := W.array_mass_shift h (Update.fill K a x)
  have hk : K.restrict (Update.fill K a x) = x :=
    funext fun i => by simp [Update.fill,i.property]
  have hj : J.restrict (Update.fill J a (e x)) = e x :=
    funext fun i => by simp [Update.fill,i.property]
  rw [hk,←slide_fill h,hj] at he
  rw [he,←slide_fill h]

end UniqueCFT.Report.Allowed
end
