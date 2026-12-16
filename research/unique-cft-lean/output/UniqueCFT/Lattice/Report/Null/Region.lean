module

public import UniqueCFT.Lattice.Report.RegionVersion

/-! Resampling all letters in a finite region given the exterior.
The finite sum is defined at every exterior, including tables whose
individual probabilities are zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Instrument
open scoped Classical

variable {I A : Type} [DecidableEq I] [Fintype A] {Q : I → (I → A) → Law A}
    {S : Finset I} {x y : I → A} {a : A} {f : (I → A) → ℝ}

def resample (Q : I → (I → A) → Law A) (a : A) (S : Finset I) :
    Module.End ℝ ((I → A) → ℝ) where
  toFun f x := (region Q S x (fun _ => a)).mean fun z => f (overwrite S x z)
  map_add' _ _ := funext fun _ => Law.mean_add _ _ _
  map_smul' _ _ := funext fun _ => Law.mean_const_mul _ _ _

theorem resample_apply (Q : I → (I → A) → Law A) (a : A) (S : Finset I)
    (f : (I → A) → ℝ) (x : I → A) :
    resample Q a S f x =
      (region Q S x (fun _ => a)).mean fun z => f (overwrite S x z) := rfl

theorem resample_le {B : ℝ} (h : ∀ y, |f y| ≤ B) :
    |resample Q a S f x| ≤ B :=
  Law.abs_mean_bound _ fun _ => h _

theorem resample_exterior (h : ∀ i, i ∉ S → x i = y i) :
    resample Q a S f x = resample Q a S f y := by
  rw [resample_apply,resample_apply,region_exterior Q _ h]
  refine congrArg (Law.mean _) (funext fun z => congrArg f (funext fun i => ?_))
  by_cases hi : i ∈ S
  · simp only [overwrite,dite_eq_left hi]
  simp only [overwrite,dite_eq_right hi,h i hi]

theorem resample_continuous [TopologicalSpace A]
    (hq : ∀ i b, Continuous (fun x => (Q i x).mass b))
    (a : A) (S : Finset I) (hf : Continuous f) :
    Continuous (resample Q a S f) := by
  unfold resample
  change Continuous (fun x => ∑ z, (region Q S x (fun _ => a)).mass z * f (overwrite S x z))
  refine continuous_finsetSum _ fun z _ => (region_continuous hq _ _ _).mul (hf.comp ?_)
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simp only [overwrite,dite_eq_left hi]
    exact continuous_const
  simp only [overwrite,dite_eq_right hi]
  exact continuous_apply _

end UniqueCFT.Report.Null
end
