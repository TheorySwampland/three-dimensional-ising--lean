module

public import StressTensor.Kernel.Weak
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Simultaneous weak compactness for a finite family of dual vectors.
Eventual bounds suffice and may depend on the index. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] [CompleteSpace H]

theorem extract_dual (E : ℕ → H →L[ℝ] ℝ) (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖E j‖ ≤ C) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : H →L[ℝ] ℝ,
      ∀ G, Tendsto (fun j => E (s j) G) atTop (𝓝 (F G)) := by
  obtain ⟨C, hc⟩ := hb
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖E j‖) := ⟨C, hc⟩
  obtain ⟨M, hM⟩ := hbd.bddAbove_range
  let u := fun j => (InnerProductSpace.toDual ℝ H).symm (E j)
  have hu (j : ℕ) : ‖u j‖ ≤ M := by
    unfold u
    rw [LinearIsometryEquiv.norm_map]
    exact hM (Set.mem_range_self _)
  obtain ⟨s, x, hs, _, hx⟩ := extract (LinearIsometry.id : H →ₗᵢ[ℝ] H) hu
  refine ⟨s, hs, InnerProductSpace.toDual ℝ H x, fun G => ?_⟩
  have he (j : ℕ) : ⟪G, u j⟫ = E j G := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact (hx G).congr fun j => he _

theorem extract_finite {ι : Type*} (E : ι → ℕ → H →L[ℝ] ℝ)
    (hb : ∀ i, ∃ C : ℝ, ∀ᶠ j in atTop, ‖E i j‖ ≤ C) (S : Finset ι) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ∈ S, ∃ F : H →L[ℝ] ℝ,
      ∀ G, Tendsto (fun j => E i (s j) G) atTop (𝓝 (F G)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i S _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨C, hc⟩ := hb i
    obtain ⟨t, ht, F, hf⟩ := extract_dual (fun j => E i (s j))
      ⟨C, hs.tendsto_atTop.eventually hc⟩
    refine ⟨s ∘ t, hs.comp ht, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨F, hf⟩
    obtain ⟨G, hg⟩ := h k hk
    exact ⟨G, fun v => (hg v).comp ht.tendsto_atTop⟩

end StressTensor.Kernel
end
