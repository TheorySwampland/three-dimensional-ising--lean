module

public import UniqueCFT.Analysis.Rigidity.Velocity.Ratio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descending one length level. A loss on the smaller chords can
be paid for by a bound on the flow remaining on longer chords.
The two-sided estimates on measured rates include equal lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {K ε η T A W e d a b : ℝ}

theorem threshold_step (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (he : 0 ≤ e) (hl : e ≤ d)
    (hd : W*d ≤ T) (hA : |A| ≤ T) (hz : e = 0 → A = 0)
    (hp : e < d → -(K*e*W) ≤ A)
    (ha : comparable ε η e d a b) (hb : comparable ε η d e b a) :
    b*A ≤ a*A + (K+1)*ε*T := by
  rcases he.eq_or_lt with h|h
  · rw [hz h.symm,mul_zero,mul_zero]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hb',ha',_⟩ := ha h hl
  have hh (ht : |b-a| ≤ ε) : b*A ≤ a*A + (K+1)*ε*T := by
    have hm : (b-a)*A ≤ ε*T := (le_abs_self ((b-a)*A)).trans (by
      rw [abs_mul]
      exact mul_le_mul ht hA (abs_nonneg _) hε)
    linarith only [hm,mul_nonneg (mul_nonneg hK hε) hT]
  rcases le_total a b with hab|hab
  · exact hh (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith only [hb'])
  rcases hl.eq_or_lt with h'|h'
  · have ha'' := (hb (h.trans_eq h') h'.ge).1
    exact hh (by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; linarith only [ha''])
  have hu := mul_le_mul_of_nonneg_left (hp h') (sub_nonneg.mpr hab)
  have hv := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha' hW) hK
  have hw := mul_le_mul_of_nonneg_left hd (mul_nonneg hK hε)
  linarith only [hu,hv,hw,mul_nonneg hε hT]

variable {ι : Type*}

def properCost (K M : ℝ) (s : Finset ι) (d w A : ι → ℝ) : Prop :=
  ∀ t ≥ (0:ℝ), (∃ i ∈ s, t < d i) →
    -(K*t*(M+∑ i ∈ s.filter (fun i => t < d i), w i)) ≤
      ∑ i ∈ s.filter (fun i => d i ≤ t), A i

variable {M : ℝ} {s : Finset ι} {d w A : ι → ℝ} {i : ι}

theorem properCost.erase (h : properCost K M s d w A) (hi : i ∈ s)
    (hm : ∀ j ∈ s, d j ≤ d i) : properCost K (M+w i) (s.erase i) d w A := by
  rintro t ht ⟨j,hj,hl⟩
  have hj' := mem_of_mem_erase hj
  have hti := hl.trans_le (hm j hj')
  have hh := h t ht ⟨j,hj',hl⟩
  rw [← insert_erase hi,filter_insert,filter_insert,ite_eq_left hti,ite_eq_right hti.not_ge,
    sum_insert (by simp),←add_assoc] at hh
  exact hh

theorem properCost.long (h : properCost K M s d w A) (hi : i ∈ s)
    {t : ℝ} (ht : 0 ≤ t) (hi' : t < d i) (hm : ∀ j ∈ s.erase i, d j ≤ t) :
    -(K*t*(M+w i)) ≤ ∑ j ∈ s.erase i, A j := by
  have hs : (s.erase i).filter (fun j => t < d j) = ∅ :=
    filter_eq_empty_iff.mpr fun j hj => (hm j hj).not_gt
  have hh := h t ht ⟨i,hi,hi'⟩
  rw [← insert_erase hi,filter_insert,filter_insert,ite_eq_left hi',ite_eq_right hi'.not_ge,
    hs,filter_true_of_mem hm,sum_insert (by simp),sum_empty,add_zero] at hh
  exact hh

end UniqueCFT.Rigidity.Velocity.Circuit
end
