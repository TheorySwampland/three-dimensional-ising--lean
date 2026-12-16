module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Sampling compact convex constraints with a fixed number of indices.
Repetitions allow the sample space to be independent of the index set. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : ι → Set E} {n : ℕ}

theorem helly_sample (hn : Module.finrank ℝ E + 1 ≤ n)
    (hc : ∀ i, Convex ℝ (K i)) (hk : ∀ i, IsCompact (K i))
    (hf : ∀ q : Fin n → ι, ∃ v, ∀ i, v ∈ K (q i)) :
    ∃ v, ∀ i, v ∈ K i := by
  classical
  suffices (⋂ i, K i).Nonempty from by simpa only [Set.Nonempty,mem_iInter] using this
  apply Convex.helly_theorem_compact' hc hk
  intro I hI
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨0,mem_iInter.mpr fun j => isEmptyElim j⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n) by simpa using hI.trans hn)
  let q := Function.extend e (fun i : I => i.val) (fun _ => h.some)
  obtain ⟨v,hv⟩ := hf q
  refine ⟨v,mem_iInter₂.mpr fun i hi => ?_⟩
  have he : q (e ⟨i,hi⟩) = i := e.injective.extend_apply _ _ _
  exact he ▸ hv (e ⟨i,hi⟩)

end UniqueCFT.Rigidity.Velocity
