module

public import UniqueCFT.Lattice.Strip.Window.OddsPiece

/-! Boolean operations on moving planar records. Outside arbitrarily
thin neighborhoods of finitely many rectifiable seams, the sampled
indices must agree with a fixed region. This tolerates mesh-dependent
translations and all choices at shared edges. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Set Filter Metric Bornology

/-- Position of a sampled planar index in the unrotated frame used
by the three-dimensional spin realization. -/
def planarPoint (a : ℝ) (i : PlaneSite) : ℂ := a • Sweep.position (1, 0) i

def RegularRecord (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) : Prop :=
  ∃ U Γ : Set ℂ, IsBounded U ∧ IsCompact Γ ∧ CurveCover Γ ∧ frontier U ⊆ Γ ∧
    ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ i : PlaneSite,
      planarPoint (a n) i ∉ thickening d Γ → (i ∈ S n ↔ planarPoint (a n) i ∈ U)

variable {a : ℕ → ℝ} {S T : ℕ → Finset PlaneSite} {U V Γ Λ : Set ℂ}

theorem frontier_union_seam (h : frontier U ⊆ Γ) (g : frontier V ⊆ Λ) :
    frontier (U ∪ V) ⊆ Γ ∪ Λ := by
  intro x hx
  rcases frontier_union_subset U V hx with hu | hv
  · exact Or.inl (h hu.1)
  · exact Or.inr (g hv.2)

theorem frontier_inter_seam (h : frontier U ⊆ Γ) (g : frontier V ⊆ Λ) :
    frontier (U ∩ V) ⊆ Γ ∪ Λ := by
  intro x hx
  rcases frontier_inter_subset U V hx with hu | hv
  · exact Or.inl (h hu.1)
  · exact Or.inr (g hv.2)

private theorem away_union {d : ℝ} {x : ℂ} (hx : x ∉ thickening d (Γ ∪ Λ)) :
    x ∉ thickening d Γ ∧ x ∉ thickening d Λ :=
  ⟨fun h => hx (thickening_subset_of_subset _ subset_union_left h),
    fun h => hx (thickening_subset_of_subset _ subset_union_right h)⟩

namespace RegularRecord

theorem empty (a : ℕ → ℝ) : RegularRecord a (fun _ => ∅) := by
  refine ⟨∅, ∅, isBounded_empty, isCompact_empty, CurveCover.empty, by simp, ?_⟩
  exact fun _ _ => .of_forall fun _ _ _ => by simp

theorem congr (h : RegularRecord a S) (he : ∀ᶠ n in atTop, S n = T n) :
    RegularRecord a T := by
  obtain ⟨U, Γ, hu, hc, hΓ, hf, hs⟩ := h
  refine ⟨U, Γ, hu, hc, hΓ, hf, fun d hd => ?_⟩
  filter_upwards [hs d hd, he] with n hn he'
  rwa [← he']

theorem union (h : RegularRecord a S) (g : RegularRecord a T) :
    RegularRecord a (fun n => S n ∪ T n) := by
  obtain ⟨U, Γ, hu, hc, hΓ, hf, hs⟩ := h
  obtain ⟨V, Λ, hv, hd, hΛ, hg, ht⟩ := g
  refine ⟨U ∪ V, Γ ∪ Λ, hu.union hv, hc.union hd, hΓ.union hΛ, frontier_union_seam hf hg,
    fun d hd => ?_⟩
  filter_upwards [hs d hd, ht d hd] with n hn hm
  intro i hi
  rw [Finset.mem_union, hn i (away_union hi).1, hm i (away_union hi).2]
  rfl

theorem inter (h : RegularRecord a S) (g : RegularRecord a T) :
    RegularRecord a (fun n => S n ∩ T n) := by
  obtain ⟨U, Γ, hu, hc, hΓ, hf, hs⟩ := h
  obtain ⟨V, Λ, _, hd, hΛ, hg, ht⟩ := g
  refine ⟨U ∩ V, Γ ∪ Λ, hu.subset inter_subset_left, hc.union hd, hΓ.union hΛ,
    frontier_inter_seam hf hg, fun d hd => ?_⟩
  filter_upwards [hs d hd, ht d hd] with n hn hm
  intro i hi
  rw [Finset.mem_inter, hn i (away_union hi).1, hm i (away_union hi).2]
  rfl

theorem sdiff (h : RegularRecord a S) (g : RegularRecord a T) :
    RegularRecord a (fun n => S n \ T n) := by
  obtain ⟨U, Γ, hu, hc, hΓ, hf, hs⟩ := h
  obtain ⟨V, Λ, _, hd, hΛ, hg, ht⟩ := g
  have hf' : frontier Vᶜ ⊆ Λ := by rwa [frontier_compl]
  refine ⟨U ∩ Vᶜ, Γ ∪ Λ, hu.subset inter_subset_left, hc.union hd, hΓ.union hΛ,
    frontier_inter_seam hf hf', fun d hd => ?_⟩
  filter_upwards [hs d hd, ht d hd] with n hn hm
  intro i hi
  rw [Finset.mem_sdiff, hn i (away_union hi).1, hm i (away_union hi).2]
  rfl

/-- Cutting by an unbounded exterior is permitted. Its frontier needs
only a compact rectifiable cover. -/
theorem filter (h : RegularRecord a S) (V : Set ℂ) (hc : IsCompact Λ)
    (hl : CurveCover Λ) (hf : frontier V ⊆ Λ)
    (he : ∀ n i, i ∈ T n ↔ i ∈ S n ∧ planarPoint (a n) i ∈ V) :
    RegularRecord a T := by
  obtain ⟨U, Γ, hu, hk, hΓ, hg, hs⟩ := h
  refine ⟨U ∩ V, Γ ∪ Λ, hu.subset inter_subset_left, hk.union hc, hΓ.union hl,
    frontier_inter_seam hg hf, fun d hd => ?_⟩
  filter_upwards [hs d hd] with n hn
  intro i hi
  rw [he n i, hn i (away_union hi).1]
  rfl

theorem biUnion {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (X : ι → ℕ → Finset PlaneSite) (h : ∀ i ∈ J, RegularRecord a (X i)) :
    RegularRecord a (fun n => J.biUnion (fun i => X i n)) := by
  induction J using Finset.induction_on with
  | empty => simpa using empty a
  | @insert i J hi ih =>
    have h' := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.biUnion_insert] using (h i (Finset.mem_insert_self i J)).union h'

end RegularRecord
end UniqueCFT.StripWindow.Likelihood
end
