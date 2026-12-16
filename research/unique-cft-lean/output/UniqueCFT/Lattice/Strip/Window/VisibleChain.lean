module

public import UniqueCFT.Lattice.Strip.Window.VisibleRatio

/-! The conditional chain rule preserves measurability in the same
limiting record, including when the local blocks overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω : Type*} [DecidableEq ι] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ν : ProbabilityMeasure (ι → Bool)}
    {σ : ℕ → Ω → (ι → Bool)} {S T E F : ℕ → Finset ι}

theorem VisibleRatio.empty (hp : Positive ν) :
    VisibleRatio ν μ m σ (fun _ => ∅) E F := by
  have hr (A B : Finset ι) (x : ι → Bool) : ratio ν ∅ A B x = 1 := by
    simp only [ratio, given, Finset.empty_union, div_self (mass_pos hp _ _).ne', div_one]
  refine ⟨fun _ => 1, measurable_const, ?_, .of_forall fun _ => zero_lt_one⟩
  intro ε hε
  simpa only [hr, edist_self, Set.ofPred_false, not_le.mpr hε, measure_empty] using
    (tendsto_const_nhds (x := (0 : ENNReal)) (f := atTop (α := ℕ)))

theorem VisibleRatio.congr (h : VisibleRatio ν μ m σ S E F) (he : ∀ᶠ n in atTop, S n = T n) :
    VisibleRatio ν μ m σ T E F := by
  apply Visible.congr h
  filter_upwards [he] with n hn
  rw [hn]

variable [IsFiniteMeasure μ]

theorem VisibleRatio.chain (h : VisibleRatio ν μ m σ S E F)
    (g : VisibleRatio ν μ m σ T (fun n => S n ∪ E n) F)
    (hp : Positive ν) (hm : ∀ n, Measurable (σ n)) :
    VisibleRatio ν μ m σ (fun n => S n ∪ T n) E F := by
  have m₁ (A B : Finset ι) (n : ℕ) := (measurable_ratio ν A B (F n)).comp (hm n)
  have hu := Visible.mul h g (fun n =>
    ((m₁ (S n) (E n) n).mul (m₁ (T n) (S n ∪ E n) n)).aestronglyMeasurable)
  exact hu.congr (.of_forall fun n => .of_forall fun x =>
    (Likelihood.chain hp (S n) (T n) (E n) (F n) (σ n x)).symm)

end Likelihood

end UniqueCFT.StripWindow
end
