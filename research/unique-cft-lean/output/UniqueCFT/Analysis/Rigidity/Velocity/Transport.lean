module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair positive and negative masses in their order along a path.
The transport array is the mixed difference of the smaller of the two
cumulative masses. No cancellation remains across any cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset

def transportMass (v : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, (v i)⁺

private theorem mass_step (v : ℕ → ℝ) (k : ℕ) : transportMass v (k+1) = transportMass v k + (v k)⁺ :=
  sum_range_succ _ _

private theorem mass_mono (v : ℕ → ℝ) : Monotone (transportMass v) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [mass_step]
  exact le_add_of_nonneg_right (posPart_nonneg _)

private theorem mass_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ transportMass v k :=
  sum_nonneg fun _ _ => posPart_nonneg _

private theorem balance_mass (v : ℕ → ℝ) (k : ℕ) :
    transportMass v k - transportMass (-v) k = ∑ i ∈ range k, v i := by
  rw [transportMass,transportMass,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => posPart_sub_negPart (v i)

def transport (v : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (min (transportMass v (i+1)) (transportMass (-v) (j+1)) - min (transportMass v i) (transportMass (-v) (j+1))) -
    (min (transportMass v (i+1)) (transportMass (-v) j) - min (transportMass v i) (transportMass (-v) j))

private theorem min_increment {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    min b c - min a c ≤ min b d - min a d := by
  rcases le_total a c with h|h
  · rw [min_eq_left h,min_eq_left (h.trans hcd)]
    exact sub_le_sub (min_le_min le_rfl hcd) le_rfl
  rw [min_eq_right h,min_eq_right (h.trans hab),sub_self]
  exact sub_nonneg.mpr (min_le_min hab le_rfl)

theorem transport_nonneg (v : ℕ → ℝ) (i j : ℕ) : 0 ≤ transport v i j :=
  sub_nonneg.mpr (min_increment (mass_mono v (Nat.le_succ i))
    (mass_mono (-v) (Nat.le_succ j)))

theorem transport_neg (v : ℕ → ℝ) (i j : ℕ) : transport (-v) i j = transport v j i := by
  simp only [transport,neg_neg]
  rw [min_comm (transportMass (-v) (i+1)) (transportMass v (j+1)),min_comm (transportMass (-v) i) (transportMass v (j+1)),
    min_comm (transportMass (-v) (i+1)) (transportMass v j),min_comm (transportMass (-v) i) (transportMass v j)]
  ring

variable {v : ℕ → ℝ} {i j k n : ℕ}

private theorem transport_left (h : 0 < transport v i j) : 0 < v i := by
  by_contra! hn
  have he : transportMass v (i+1) = transportMass v i := by
    rw [mass_step,show (v i)⁺ = 0 from sup_eq_right.mpr hn,add_zero]
  simp only [transport,he,sub_self,lt_self_iff_false] at h

theorem transport_sign (h : 0 < transport v i j) : 0 < v i ∧ v j < 0 := by
  have hr : 0 < transport (-v) j i := (transport_neg v j i).symm ▸ h
  exact ⟨transport_left h,neg_pos.mp (transport_left hr)⟩

private theorem transport_prefix (v : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ range n, transport v i j =
      min (transportMass v (i+1)) (transportMass (-v) n) - min (transportMass v i) (transportMass (-v) n) := by
  unfold transport
  rw [sum_range_sub (fun j => min (transportMass v (i+1)) (transportMass (-v) j) -
    min (transportMass v i) (transportMass (-v) j)),show transportMass (-v) 0 = 0 by simp [transportMass],
    min_eq_right (mass_nonneg _ _),min_eq_right (mass_nonneg _ _),sub_self,sub_zero]

private theorem transport_rectangle (v : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range n, transport v i j = min (transportMass v k) (transportMass (-v) n) := by
  simp only [transport_prefix]
  rw [sum_range_sub (fun i => min (transportMass v i) (transportMass (-v) n)),
    show transportMass v 0 = 0 by simp [transportMass],min_eq_left (mass_nonneg _ _),sub_zero]

theorem transport_row (h : (∑ i ∈ range (n+1), v i) = 0) (hi : i ≤ n) :
    ∑ j ∈ range (n+1), transport v i j = (v i)⁺ := by
  have he := sub_eq_zero.mp ((balance_mass v (n+1)).trans h)
  rw [transport_prefix,←he,min_eq_left (mass_mono v (Nat.succ_le_succ hi)),
    min_eq_left (mass_mono v (hi.trans (Nat.le_succ n))),mass_step,add_sub_cancel_left]

private theorem opposite_mass (h : (∑ i ∈ range (n+1), v i) = 0) :
    (∑ i ∈ range (n+1), (-v) i) = 0 := by
  simp only [Pi.neg_apply,sum_neg_distrib,h,neg_zero]

theorem transport_col (h : (∑ i ∈ range (n+1), v i) = 0) (hj : j ≤ n) :
    ∑ i ∈ range (n+1), transport v i j = (-v j)⁺ := by
  simpa only [transport_neg,Pi.neg_apply] using transport_row (opposite_mass h) hj

private theorem transport_forward (h : (∑ i ∈ range (n+1), v i) = 0) (hk : k ≤ n) :
    ∑ i ∈ range (k+1), ∑ j ∈ Ico (k+1) (n+1), transport v i j =
      transportMass v (k+1) - min (transportMass v (k+1)) (transportMass (-v) (k+1)) := by
  have he := sub_eq_zero.mp ((balance_mass v (n+1)).trans h)
  simp only [sum_Ico_eq_sub _ (Nat.succ_le_succ hk),sum_sub_distrib,transport_rectangle]
  rw [←he,min_eq_left (mass_mono v (Nat.succ_le_succ hk))]

theorem transport_cut (h : (∑ i ∈ range (n+1), v i) = 0) (hk : k ≤ n) :
    ∑ i ∈ range (k+1), ∑ j ∈ Ico (k+1) (n+1), (transport v i j + transport v j i) =
      |∑ i ∈ range (k+1), v i| := by
  have hr := transport_forward (opposite_mass h) hk
  simp only [transport_neg,neg_neg] at hr
  simp only [sum_add_distrib]
  rw [transport_forward h hk,hr,←balance_mass,min_comm (transportMass (-v) (k+1)) (transportMass v (k+1))]
  rcases le_total (transportMass v (k+1)) (transportMass (-v) (k+1)) with he|he
  · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)]
    ring
  rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
  ring

end UniqueCFT.Rigidity.Velocity
end
