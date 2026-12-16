module

public import UniqueCFT.Analysis.Rigidity.Velocity.Transport

/-! A positive parcel crosses every intervening cut in the direction
of the net scalar flow. The estimate also bounds the size of the
parcel at each cut, without assuming that the whole list is balanced. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Velocity

open Finset

variable {v : ℕ → ℝ} {i j k : ℕ}

theorem transportMass_mono (v : ℕ → ℝ) : Monotone (transportMass v) :=
  monotone_nat_of_le_succ fun n => by
    unfold transportMass
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (posPart_nonneg _)

theorem transportMass_net (v : ℕ → ℝ) (k : ℕ) :
    transportMass v k - transportMass (-v) k = ∑ i ∈ range k, v i := by
  rw [transportMass,transportMass,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => posPart_sub_negPart (v i)

theorem transport_overlap (h : 0 < transport v i j) :
    transport v i j ≤ transportMass v (i+1) - transportMass (-v) j := by
  have h₁ := transportMass_mono v (Nat.le_succ i)
  have h₂ := transportMass_mono (-v) (Nat.le_succ j)
  have he : transportMass (-v) j < transportMass v (i+1) := by
    by_contra! hn
    rw [transport,min_eq_left (hn.trans h₂),min_eq_left ((h₁.trans hn).trans h₂),
      min_eq_left hn,min_eq_left (h₁.trans hn),sub_self] at h
    exact lt_irrefl _ h
  rw [transport,min_eq_right he.le,sub_sub_sub_comm]
  refine (sub_le_self _ (sub_nonneg.mpr (min_le_min le_rfl h₂))).trans ?_
  exact sub_le_sub (min_le_left _ _) le_rfl

theorem transport_up (h : 0 < transport v i j) (hi : i ≤ k) (hj : k < j) :
    transport v i j ≤ ∑ t ∈ range (k+1), v t := by
  rw [←transportMass_net]
  exact (transport_overlap h).trans (sub_le_sub
    (transportMass_mono v (Nat.succ_le_succ hi)) (transportMass_mono (-v) hj))

theorem transport_down (h : 0 < transport v i j) (hj : j ≤ k) (hi : k < i) :
    transport v i j ≤ -∑ t ∈ range (k+1), v t := by
  have h' : 0 < transport (-v) j i := by rwa [transport_neg]
  simpa only [transport_neg,Pi.neg_apply,sum_neg_distrib] using transport_up h' hj hi

end UniqueCFT.Rigidity.Velocity
end
