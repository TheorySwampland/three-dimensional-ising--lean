module

public import UniqueCFT.Selection.Loop.RepairCost

/-! Finite sums of the tested normal costs. The number of summands
may depend on the fixed multiplier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.VanishingMajorant

open Filter MeasureTheory UniqueCFT.Geometry
open scoped Topology

variable {ι Ω : Type*} [MeasurableSpace Ω] {l : Filter ι}
    {μ : ι → Measure Ω} {f g : ι → Ω → ℝ} {c : ℝ}

theorem mono (hg : VanishingMajorant l μ g) (he : ∀ᶠ i in l, ∀ᵐ z ∂μ i, f i z ≤ g i z) :
    VanishingMajorant l μ f := by
  obtain ⟨u,hu,hg'⟩ := hg
  exact ⟨u,hu,(he.and hg').mono fun _ h => (h.1.and h.2).mono fun _ hx => hx.1.trans hx.2⟩

theorem const_mul (hf : VanishingMajorant l μ f) (hc : 0 ≤ c) :
    VanishingMajorant l μ (fun i z => c*f i z) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨fun i z => c*u i z,⟨hu.finite.mono fun _ h => h.const_mul _,?_⟩,
    he.mono fun _ h => h.mono fun _ hx => mul_le_mul_of_nonneg_left hx hc⟩
  simpa only [TestedError,integral_const_mul,mul_zero] using hu.small.const_mul c

theorem sum_range {F : ℕ → ι → Ω → ℝ} (n : ℕ)
    (hf : ∀ k, VanishingMajorant l μ (F k)) :
    VanishingMajorant l μ (fun i z => ∑ k ∈ Finset.range n, F k i z) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨fun _ _ => 0,⟨.of_forall fun _ => integrable_zero _ _ _,?_⟩,
      .of_forall fun _ => .of_forall fun _ => le_rfl⟩
    simp only [TestedError,integral_zero]
    exact tendsto_const_nhds
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf n)

end UniqueCFT.Selection.VanishingMajorant
end
