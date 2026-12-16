module

public import UniqueCFT.Lattice.Strip.Window.Draw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recovery on a dense set of scalar observables suffices.
The recovered limit space is automatically separable since only
countably many finite alphabets enter a given sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D TopologicalSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : UniqueCFT.Transfer.Copies μ ν} {U : ℕ → Finset PlaneSite}
    {e : E →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- The selected approximant may vary with the accuracy as well as
with the volume. No diagonal choice is required from the user. -/
theorem Reads.of_dense {D : Set E} (hd : Dense D)
    (h : ∀ a ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ f : Pattern (U n) → Pattern (U n) → ℝ,
        dist ((draw Z n (U n)).lift f) (e a) < ε) :
    Reads Z U e := by
  intro a
  let S (n : ℕ) := Set.range (fun f => dist ((draw Z n (U n)).lift f) (e a))
  have hb (n) : BddBelow (S n) := ⟨0, Set.forall_mem_range.mpr fun _ => dist_nonneg⟩
  have hh (n) : ∃ f, dist ((draw Z n (U n)).lift f) (e a) <
      sInf (S n) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := exists_lt_of_csInf_lt
      (show (S n).Nonempty from Set.range_nonempty _)
      (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨f, hf⟩
  choose f hf using hh
  refine ⟨f, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨b, hba, hbd⟩ := Metric.dense_iff.mp hd a _ hp
  have he : dist (e b) (e a) < ε / 3 := by rw [e.dist_map]; exact hba
  filter_upwards [h b hbd _ hp,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hp] with n hn ht
  obtain ⟨g, hg⟩ := hn
  have hu := (csInf_le (hb n) (Set.mem_range_self g)).trans
    (dist_triangle ((draw Z n (U n)).lift g) (e b) (e a))
  linarith only [hf n, he, hg, ht, hu]

set_option synthInstance.maxSize 512 in
theorem Realization.separable (L : Realization P ν μ E) : SeparableSpace E := by
  let C := L.coupled.coupling
  have hs : TopologicalSpace.IsSeparable (⋃ n, Set.range (C.observation n)) :=
    isSeparable_iUnion.mpr fun n => isSeparable_range (C.observation n).continuous
  have he := L.embed.isEmbedding.isSeparable_preimage hs.closure
  refine isSeparable_univ_iff.mp (he.mono ?_)
  intro a _
  obtain ⟨u, hu⟩ := C.recover a
  exact mem_closure_of_tendsto hu
    (.of_forall fun n => Set.mem_iUnion.mpr ⟨n, Set.mem_range_self (u n)⟩)

end UniqueCFT.StripWindow
end
