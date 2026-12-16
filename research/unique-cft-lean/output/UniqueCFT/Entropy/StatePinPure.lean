module

public import UniqueCFT.Entropy.StatePure
public import UniqueCFT.Analysis.Odds

/-! Local conditioning preserves relative odds and therefore purity.
The measured sites may overlap the tested sites. Incompatible patterns
have zero mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open MeasureTheory Mixing

variable {ι : Type*} [DecidableEq ι] {s t k : Finset ι}

theorem exists_pattern_inter (p : Pattern k) (x : Pattern s)
    (h : (cylinder p ∩ cylinder x).Nonempty) :
    ∃ y : Pattern (k ∪ s), cylinder y = cylinder p ∩ cylinder x := by
  obtain ⟨ω, hp, hx⟩ := h
  change readPattern k ω = p at hp
  change readPattern s ω = x at hx
  subst p x
  refine ⟨readPattern (k ∪ s) ω, ?_⟩
  ext η
  change readPattern (k ∪ s) η = readPattern (k ∪ s) ω ↔
    readPattern k η = readPattern k ω ∧ readPattern s η = readPattern s ω
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e ⟨i, Finset.mem_union_left _ i.prop⟩,
      funext fun i => congrFun e ⟨i, Finset.mem_union_right _ i.prop⟩⟩
  · rintro ⟨a,b⟩
    funext i
    rcases Finset.mem_union.mp i.prop with hi|hi
    · exact congrFun a ⟨i,hi⟩
    · exact congrFun b ⟨i,hi⟩

variable {ν : ProbabilityMeasure (ι → Bool)} {D : ℝ}

theorem pinned_crossRatio (p : Pattern k) (hp : weight ν p ≠ 0) (hD : 0 ≤ D)
    (h : CrossRatioBound (fun (x : Pattern (k ∪ s)) (z : Pattern t) =>
      jointWeight ν x z) D) :
    CrossRatioBound (fun (x : Pattern s) (z : Pattern t) =>
      jointWeight (PinnedLaw ν p) x z) D := by
  intro x y z w
  dsimp only
  have hge := mul_nonneg hD (mul_nonneg (jointWeight_nonneg (PinnedLaw ν p) x w)
    (jointWeight_nonneg (PinnedLaw ν p) y z))
  have hz (a : Pattern s) (b : Pattern t) (ha : ¬(cylinder p ∩ cylinder a).Nonempty) :
      jointWeight (PinnedLaw ν p) a b = 0 := by
    rw [jointWeight, pinned_apply ν p hp, ← Set.inter_assoc, Set.not_nonempty_iff_eq_empty.mp ha,
      Set.empty_inter, measureReal_empty, zero_div]
  by_cases hx : (cylinder p ∩ cylinder x).Nonempty
  · by_cases hy : (cylinder p ∩ cylinder y).Nonempty
    · obtain ⟨x', hx'⟩ := exists_pattern_inter p x hx
      obtain ⟨y', hy'⟩ := exists_pattern_inter p y hy
      simp only [jointWeight, pinned_apply ν p hp, ← Set.inter_assoc, ← hx', ← hy']
      rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h x' y' z w) (mul_self_nonneg _)
    rw [hz y w hy, mul_zero]
    exact hge
  rw [hz x z hx, zero_mul]
  exact hge

end UniqueCFT.Entropy
end
