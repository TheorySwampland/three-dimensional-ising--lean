module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
import Mathlib.Tactic.Ring

/-! First-moment bookkeeping at the occupied sites of one packet.
The residual is measured relative to the current site. It begins
with the first credit, vanishes at the last site, and changes by
the exact work of the chord and the newly received credits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : ι → ℕ} {J : ι → E} {p : ℕ → E} {w α : ι → ℝ} {k : ℕ} {q : ℕ × ℕ}

def residual (p : ℕ → E) (z : ι → ℕ) (J : ι → E) (w α : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if z i ≤ k then w i * (α i-⟪J i,p k-p (z i)⟫) else 0

def received (z : ι → ℕ) (w α : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if z i = k then w i * α i else 0

theorem received_nonneg (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i) :
    0 ≤ received z w α k :=
  sum_nonneg fun i _ => ite_nonneg (mul_nonneg (hw i) (ha i)) le_rfl

private theorem site_of_ne {i : ι} (hi : w i ≠ 0) : z i ∈ sites z w :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem residual_first (hk : ∀ i ∈ sites z w, k ≤ i) :
    residual p z J w α k = received z w α k := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  rcases (hk _ (site_of_ne hi)).eq_or_lt with h|h
  · simp [h]
  simp [h.not_ge,h.ne']

theorem residual_last (hk : ∀ i ∈ sites z w, i ≤ k) (hJ : net J w = 0)
    (hm : (∑ i, w i * ⟪J i,p (z i)⟫) = -(∑ i, w i * α i)) :
    residual p z J w α k = 0 := by
  have h : (∑ i, w i * ⟪J i,p k⟫) = 0 := by
    simpa only [net,sum_inner,real_inner_smul_left,inner_zero_left] using
      congrArg (fun x => ⟪x,p k⟫) hJ
  calc
    _ = ∑ i, w i * (α i-⟪J i,p k-p (z i)⟫) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      exact ite_eq_left (hk _ (site_of_ne hi))
    _ = 0 := by
      simp only [inner_sub_right,mul_sub,sum_sub_distrib,h,hm]
      ring

theorem residual_gap (hq : q ∈ gaps (sites z w)) (p : ℕ → E) (J : ι → E) (α : ι → ℝ) :
    ⟪flow z J w q.1,p q.2-p q.1⟫ =
      residual p z J w α q.1 - residual p z J w α q.2 + received z w α q.2 := by
  obtain ⟨_,hlt,hsp⟩ := mem_filter.mp hq
  rw [flow,sum_inner,residual,residual,received,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  rcases hsp _ (site_of_ne hi) with h|h
  · have he := h.trans_lt hlt
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left he.le,ite_eq_right he.ne,
      real_inner_smul_left]
    simp only [inner_sub_right]
    ring
  rw [ite_eq_right (hlt.trans_le h).not_ge,ite_eq_right (hlt.trans_le h).not_ge,
    inner_zero_left]
  rcases h.eq_or_lt with e|e
  · simp [e]
  simp [e.not_ge,e.ne']

end UniqueCFT.Rigidity.Velocity.Circuit
end
