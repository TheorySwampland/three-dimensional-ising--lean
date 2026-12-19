module

public import StressTensor.IsingIII.OPE.Exterior

/-! A compact separated family has one positive shell radius for all
its positions and one compact set containing all stress polarizations. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {k m : ℕ} {S : Set (Point 2 × Config 2 k × Config 2 m × (Fin k → Tensor))}

/-- For each pair of slots, take the closest configuration in the
compact family. Finitely many such tests suffice for a common radius. -/
theorem compact_room (hc : IsCompact S)
    (hs : ∀ p x y A, (p,x,y,A) ∈ S → IsSeparated (Fin.cons p x) y) :
    ∃ ρ > 0, ∀ p x y A, (p,x,y,A) ∈ S → Joint.Room x y p ρ := by
  by_cases hn : S.Nonempty
  · let F (u : Point 2 × Config 2 k × Config 2 m × (Fin k → Tensor)) :
        Fin (k+1) ⊕ Fin m → Point 2 := Sum.elim (Fin.cons u.1 u.2.1) u.2.2.1
    have hF (i : Fin (k+1) ⊕ Fin m) : Continuous (fun u => F u i) := by
      rcases i with i | j
      · cases i using Fin.cases with
        | zero =>
          simp only [F, Sum.elim_inl, Fin.cons_zero]
          exact continuous_fst
        | succ i =>
          simp only [F, Sum.elim_inl, Fin.cons_succ]
          exact (continuous_apply i).comp continuous_snd.fst
      exact (continuous_apply j).comp continuous_snd.snd.fst
    have ht : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ u ∈ S,
        2 * ρ < dist (F u i) (F u j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hn ((hF i).dist (hF j)).continuousOn
      have hi : Function.Injective (F u) :=
        Sum.elim_injective.mpr (separated_iff.mp (hs _ _ _ _ hu))
      filter_upwards [Joint.eventually_apart hi] with ρ hρ hij v hv
      exact (hρ i j hij).trans_le (hmin hv)
    obtain ⟨ρ,hρ,hd⟩ :=
      ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and ht).exists
    exact ⟨ρ,hρ,fun p x y A hu => ⟨hρ,fun i j hij => hd i j hij (p,x,y,A) hu⟩⟩
  exact ⟨1,one_pos,fun _ _ _ _ hu => (hn ⟨_,hu⟩).elim⟩

/-- The finite union of all polarization images is compact, including
when there are no stress slots. -/
theorem compact_polarizations (hc : IsCompact S) :
    ∃ U : Set Tensor, IsCompact U ∧ ∀ p x y A, (p,x,y,A) ∈ S → ∀ i, A i ∈ U := by
  let P (i : Fin k) (u : Point 2 × Config 2 k × Config 2 m × (Fin k → Tensor)) := u.2.2.2 i
  refine ⟨⋃ i, P i '' S, isCompact_iUnion (fun i => hc.image ?_), ?_⟩
  · exact (continuous_apply i).comp continuous_snd.snd.snd
  exact fun p x y A hu i => Set.mem_iUnion.mpr ⟨i,(p,x,y,A),hu,rfl⟩

end StressTensor.IsingIII.OPE
