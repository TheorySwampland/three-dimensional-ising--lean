module

public import UniqueCFT.Entropy.Curve.CopyRead

/-! A pair of spectators keeps its joint reading under the record
isometry. Their join in the direct sum is the diagonal copy of their
original join. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification RecordCopy Set MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E P F : VonNeumannAlgebra H} {Ω : H} {n : ℕ} [NeZero n]

theorem Amplification.entry_commutes
    {X : Space (Fin n) H →L[ℂ] Space (Fin n) H} (hX : X ∈ (lift (Fin n) P).commutant)
    (i j : Fin n) : entry X i j ∈ P.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  rw [←left,←right,VonNeumannAlgebra.mem_commutant_iff.mp hX _ (diag_mem _ hb)]

theorem Amplification.lift_join (n : ℕ) [NeZero n] (P F : VonNeumannAlgebra H) :
    lift (Fin n) (join P F) = join (lift (Fin n) P) (lift (Fin n) F) := by
  refine le_antisymm ?_
    (join_le.mpr ⟨lift_mono _ (le_join_left _ _),lift_mono _ (le_join_right _ _)⟩)
  rintro _ ⟨a,ha,rfl⟩
  rw [←(join (lift (Fin n) P) (lift (Fin n) F)).commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  apply entry_ext
  intro i j
  have he : entry X i j ∈ (join P F).commutant := by
    rw [commutant_join] at hX ⊢
    exact ⟨entry_commutes hX.1 _ _,entry_commutes hX.2 _ _⟩
  rw [right,left,VonNeumannAlgebra.mem_commutant_iff.mp he _ ha]

namespace RecordChart

variable (e : RecordChart E n)

omit [NeZero n] in
theorem pull_diag {a : H →L[ℂ] H} (ha : a ∈ E.commutant) :
    pull e.embed (diag (Fin n) a) = a := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro z
  rw [←inner_pull,e.diag_embed ha,LinearIsometry.inner_map_map]

theorem mutual_lift (hΩ : ‖Ω‖ = 1) (hp : Apart P E) (hf : Apart F E) :
    mutualInfo Ω P F =
      mutualInfo (e.embed Ω) (lift (Fin n) P) (lift (Fin n) F) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  apply congrArg (fun x => x - 1/(1+t))
  refine le_antisymm (RecordCopy.lower hΩ (e.spectator_mem hp) ?_ ht)
    (RecordCopy.upper hΩ (e.spectator_of_mem hp) ?_ ht)
  · exact fun b hb => Set.subset_centralizer_centralizer (e.spectator_mem hf b hb)
  rintro _ ⟨a,ha,rfl⟩
  rwa [e.pull_diag (hf ha)]

end RecordChart
end UniqueCFT.Entropy.PulseWord.Algebra
end
