module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedStage

/-! Passing to a smaller region for every future batch. The current
point list and all its fixed velocities stay unchanged. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Velocity

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Rule.{u} E} {S T : Set E} {n : ℕ} {ι κ : Type u} {p : ι → E}

theorem stage_mono (h : T ⊆ S) : stage κ S G n p ⊆ stage κ T G n p := by
  induction n generalizing ι with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    intro V hV
    refine stage_iff.mpr ⟨stage_start hV,fun q hq => ?_⟩
    obtain ⟨W,hW⟩ := (stage_iff.mp hV).2 q (fun j => h (hq j))
    exact ⟨W,ih hW⟩

theorem stage_depth {m : ℕ} (h : m ≤ n) : stage κ S G n p ⊆ stage κ S G m p := by
  induction m generalizing ι n with
  | zero => exact fun _ hv => stage_start hv
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ n =>
      intro V hV
      refine stage_iff.mpr ⟨stage_start hV,fun q hq => ?_⟩
      obtain ⟨W,hW⟩ := (stage_iff.mp hV).2 q hq
      exact ⟨W,ih (Nat.le_of_succ_le_succ h) hW⟩

end UniqueCFT.Rigidity.Velocity
