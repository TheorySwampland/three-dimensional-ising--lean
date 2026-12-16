module

public import UniqueCFT.Analysis.Scaling.Contraction
public import UniqueCFT.Analysis.Scaling.Split
import Mathlib.Tactic.Abel

/-!
# The three invariant projections of a compact block map

The rate one is semisimple. Faster modes are expanding, and the
remaining directions contract under a single sufficiently large
power of the original operator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter Finset
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    {s : Finset ℝ}

theorem finite_fixed (hA : IsCompactOperator A) (P : E →L[ℝ] E)
    (hp : ∀ x, P (P x) = P x) (hf : ∀ x, A (P x) = P x) :
    FiniteDimensional ℝ P.range := by
  let V := P.range
  have he : (V : Set E) = {x | P x = x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact hp y
    exact fun hx => ⟨x,hx⟩
  have hc : IsClosed (V : Set E) := by rw [he]; exact isClosed_eq P.continuous continuous_id
  have hu (x : V) : A x = (x : E) := by
    obtain ⟨x,y,h⟩ := x
    change A x = x
    rw [← h]
    exact hf y
  have hv (x : V) : (A ∘ V.subtypeL) x ∈ V := by
    change A x ∈ V
    rw [hu x]
    exact x.property
  have hid : Set.codRestrict (A ∘ V.subtypeL) V hv = id := by
    funext x
    exact Subtype.ext (hu x)
  apply (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mp
  rw [← hid]
  exact (hA.comp_clm V.subtypeL).codRestrict hv hc

namespace Resolution

def central (s : Finset ℝ) := s.filter (· = 1)
def faster (s : Finset ℝ) := s.filter (· ≠ 1)

theorem central_le (s : Finset ℝ) : central s ⊆ s := filter_subset _ _
theorem faster_le (s : Finset ℝ) : faster s ⊆ s := filter_subset _ _

theorem apart (s : Finset ℝ) : Disjoint (central s) (faster s) :=
  disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2

variable (D : Resolution A s)

theorem center_fixed (x : E) : A (D.project (central s) x) = D.project (central s) x := by
  rw [project_apply,map_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  rw [D.eigen t ht,he,one_smul]

theorem total (x : E) :
    D.remainder x + D.project (central s) x + D.project (faster s) x = x := by
  rw [add_assoc,remainder_apply,project_apply,project_apply]
  rw [central,faster,sum_filter_add_sum_filter_not _ (fun r => r = 1),sub_add_cancel]

def split [CompleteSpace E] (hA : IsCompactOperator A) : Split A where
  stable := D.remainder
  center := D.project (central s)
  unstable := D.project (faster s)
  sum := D.total
  stable_comm := D.remainder_comm
  center_comm := D.project_comm (central_le s)
  unstable_comm := D.project_comm (faster_le s)
  stable_id := D.remainder_id
  center_id := D.image_of_subset (central_le s) (Subset.refl _)
  unstable_id := D.image_of_subset (faster_le s) (Subset.refl _)
  stable_center := D.remainder_project (central_le s)
  stable_unstable := D.remainder_project (faster_le s)
  center_stable := D.project_remainder (central_le s)
  center_unstable := D.project_disjoint (central_le s) (faster_le s) (apart s)
  unstable_stable := D.project_remainder (faster_le s)
  unstable_center := D.project_disjoint (faster_le s) (central_le s) (apart s).symm
  finite := finite_fixed hA _ (D.image_of_subset (central_le s) (Subset.refl _)) D.center_fixed
  fixed := D.center_fixed
  contraction := by
    have hu := D.unstable_contract (faster_le s) (fun r hr =>
      (D.lower r (mem_filter.mp hr).1).lt_of_ne (mem_filter.mp hr).2.symm)
    filter_upwards [D.stable_contract hA,hu] with n hn hm x
    exact ⟨hn x,hm x⟩

end Resolution

/-- The block update needs only a pointwise expansion in the observed
space. There is no a priori spectral decomposition of the update. -/
theorem split_of_expansion [CompleteSpace E] (hA : IsCompactOperator A)
    (hq : ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hs : ∀ r ∈ s, 1 ≤ r)
    (h : ∀ x, ∃ c : ℝ → F, Tendsto
      (fun n : ℕ => q ((A^n) x) - ∑ r ∈ s, r^n • c r) atTop (𝓝 0)) :
    Nonempty (Split A) := by
  obtain ⟨D⟩ := resolve hA hq hs h
  exact ⟨D.split hA⟩

end UniqueCFT.Scaling
end
