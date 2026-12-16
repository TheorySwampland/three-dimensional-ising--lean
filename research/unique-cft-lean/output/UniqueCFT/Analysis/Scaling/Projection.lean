module

public import UniqueCFT.Analysis.Scaling.Resolution
import Mathlib.Tactic.Abel

/-! Projections from a real asymptotic expansion. Distinct scalar
modes annihilate each other. A scalar mode lying in the decaying
remainder is zero, so each coefficient acts as the identity on its image. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {s T U : Finset ℝ} {r t : ℝ}

theorem fading_mode {x : E} (hr : 1 ≤ r) (hx : A x = r • x)
    (hz : Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0)) : x = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  rw [← norm_zero (E := E)]
  refine ge_of_tendsto' hz.norm fun n => ?_
  rw [pow_mode hx,norm_smul,Real.norm_of_nonneg
    (pow_nonneg (zero_le_one.trans hr) _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)

namespace Resolution

variable (D : Resolution A s)

def project (D : Resolution A s) (T : Finset ℝ) := ∑ r ∈ T, D.mode r

def remainder (D : Resolution A s) := 1 - D.project s

theorem project_apply (T : Finset ℝ) (x : E) :
    D.project T x = ∑ r ∈ T, D.mode r x := by simp [project]

theorem remainder_apply (x : E) :
    D.remainder x = x - ∑ r ∈ s, D.mode r x := by
  rw [remainder,sub_apply,project_apply]
  rfl

theorem project_comm (hT : T ⊆ s) (x : E) :
    D.project T (A x) = A (D.project T x) := by
  rw [project_apply,project_apply,map_sum]
  exact sum_congr rfl fun t ht => D.comm t (hT ht) x

theorem remainder_comm (x : E) : D.remainder (A x) = A (D.remainder x) := by
  simp only [remainder,sub_apply,D.project_comm (Subset.refl s),map_sub]
  rfl

theorem fade (x : E) : Tendsto (fun n : ℕ => (A^n) (D.remainder x)) atTop (𝓝 0) := by
  rw [remainder_apply]
  exact D.decay x

theorem mode_disjoint (hr : r ∈ s) (ht : t ∈ s) (hne : r ≠ t) (x : E) :
    D.mode r (D.mode t x) = 0 := by
  by_contra h
  apply hne
  exact smul_left_injective ℝ h ((D.eigen r hr _).symm.trans
    ((D.comm r hr _).symm.trans (by rw [D.eigen t ht,map_smul])))

theorem remainder_mode (hr : r ∈ s) (x : E) : D.remainder (D.mode r x) = 0 := by
  apply fading_mode (D.lower r hr) _ (D.fade _)
  rw [← remainder_comm,D.eigen r hr,map_smul]

theorem mode_id (hr : r ∈ s) (x : E) : D.mode r (D.mode r x) = D.mode r x := by
  have h := D.remainder_mode hr x
  rw [remainder_apply,sum_eq_single_of_mem r hr
    (fun t ht hne => D.mode_disjoint ht hr hne x),sub_eq_zero] at h
  exact h.symm

theorem on_image (hT : T ⊆ s) (hr : r ∈ T) (x : E) :
    D.project T (D.mode r x) = D.mode r x := by
  rw [project_apply,sum_eq_single_of_mem r hr
    (fun _ ht hne => D.mode_disjoint (hT ht) (hT hr) hne x)]
  exact D.mode_id (hT hr) x

theorem image_of_subset (hT : T ⊆ s) (hU : U ⊆ T) (x : E) :
    D.project T (D.project U x) = D.project U x := by
  rw [D.project_apply U,map_sum]
  exact sum_congr rfl fun _ ht => D.on_image hT (hU ht) x

theorem subset_of_image (hT : T ⊆ s) (hU : U ⊆ T) (x : E) :
    D.project U (D.project T x) = D.project U x := by
  rw [D.project_apply U,D.project_apply U,D.project_apply T]
  refine sum_congr rfl fun r hr => ?_
  rw [map_sum,sum_eq_single_of_mem r (hU hr)
    (fun _ ht hne => D.mode_disjoint (hT (hU hr)) (hT ht) hne.symm x)]
  exact D.mode_id (hT (hU hr)) x

theorem project_disjoint (hT : T ⊆ s) (hU : U ⊆ s) (hu : Disjoint T U) (x : E) :
    D.project T (D.project U x) = 0 := by
  rw [D.project_apply T,D.project_apply U]
  refine sum_eq_zero fun r hr => ?_
  rw [map_sum]
  exact sum_eq_zero fun _ ht => D.mode_disjoint (hT hr) (hU ht)
    (fun h => disjoint_left.mp hu hr (h.symm ▸ ht)) x

theorem remainder_project (hT : T ⊆ s) (x : E) : D.remainder (D.project T x) = 0 := by
  rw [remainder,sub_apply,D.image_of_subset (Subset.refl s) hT]
  exact sub_self _

theorem project_remainder (hT : T ⊆ s) (x : E) : D.project T (D.remainder x) = 0 := by
  rw [remainder,sub_apply,map_sub,D.subset_of_image (Subset.refl s) hT]
  exact sub_self _

theorem remainder_id (x : E) : D.remainder (D.remainder x) = D.remainder x := by
  change D.remainder (x - D.project s x) = _
  rw [map_sub,D.remainder_project (Subset.refl s),sub_zero]

end Resolution
end UniqueCFT.Scaling
end
