module

public import UniqueCFT.Lattice.Strip.Window.FieldRatio

/-! An empty patch is the untouched side of a two-copy update.
Its conditional likelihood and both correction factors are one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {m : MeasurableSpace Ξ} {μ : Measure Ω} {X : Ω → Ξ}
    {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {E F : ℕ → Finset ι}

theorem empty_sites (hp : Positive ν) (A B : Finset ι) (x : ι → Bool) :
    ratio ν ∅ A B x = 1 := by
  simp only [ratio, given, Finset.empty_union, div_self (mass_pos hp _ _).ne', div_one]

def FieldRatio.empty (hp : Positive ν) : FieldRatio ν μ m X σ (fun _ => ∅) E F where
  C := 1
  one := le_rfl
  bound := .of_forall fun _ _ _ => by simp [empty_sites hp]
  value _ := 1
  measurable := measurable_const
  lower _ := (inv_one (G := ℝ)).le
  upper _ := le_rfl
  tendsto := by
    intro ε hε
    simpa only [Function.comp_apply, empty_sites hp, edist_self, Set.ofPred_false,
      not_le.mpr hε, measure_empty] using
      (tendsto_const_nhds (x := (0 : ENNReal)) (f := atTop (α := ℕ)))

end Likelihood

end UniqueCFT.StripWindow
end
