module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit
public import UniqueCFT.Analysis.Rigidity.Velocity.TransportCost
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

/-! Project a balanced weighted family onto a scalar direction
and use the ordered transport in that coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {ε : ℝ}

def axis (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (e : E) (i : ℕ) : ℝ :=
  if h : i < n+1 then w ⟨i,h⟩ * ⟪e,J ⟨i,h⟩⟫ else 0

def parcel (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (e : E) (i j : Fin (n+1)) :=
  transport (axis J w e) i j

def amount [Fintype ι] (B : OrthonormalBasis ι ℝ E) (p : ℕ → E)
    (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (k : ℝ → ℝ) : ℝ :=
  ∑ r, ∑ i, ∑ j, parcel J w (B r) i j * k ‖p j-p i‖ * ⟪B r,p j-p i⟫

theorem axis_apply (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (e : E) (i : Fin (n+1)) :
    axis J w e i = w i * ⟪e,J i⟫ := by simp only [axis,dite_eq_left i.isLt]

theorem axis_net (hJ : net J w = 0) (e : E) : ∑ i ∈ range (n+1), axis J w e i = 0 := by
  have h := congrArg (fun v => ⟪e,v⟫) hJ
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [net,inner_sum,real_inner_smul_right,inner_zero_right,axis_apply] using h

theorem axis_flow (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (e : E) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ range (k+1), axis J w e i = ⟪e,flow Fin.val J w k⟫ := by
  have he : range (k+1) = (range (n+1)).filter (fun i => i ≤ k) := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [he,sum_filter,←Fin.sum_univ_eq_sum_range,flow,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i:ℕ) ≤ k
  · simp only [hi,↓reduceIte,axis_apply,real_inner_smul_right]
  simp only [hi,↓reduceIte,inner_zero_right]

theorem parcel_nonneg (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (e : E)
    (i j : Fin (n+1)) : 0 ≤ parcel J w e i j := transport_nonneg _ _ _

theorem parcel_active {e : E} {i j : Fin (n+1)} (h : 0 < parcel J w e i j) :
    w i ≠ 0 ∧ w j ≠ 0 := by
  obtain ⟨hi,hj⟩ := transport_sign h
  rw [axis_apply] at hi hj
  exact ⟨left_ne_zero_of_mul hi.ne',left_ne_zero_of_mul hj.ne⟩

theorem parcel_test (hJ : net J w = 0) (e : E) (f : Fin (n+1) → ℝ) :
    ∑ i, ∑ j, parcel J w e i j * (f i-f j) = ∑ i, w i * ⟪e,J i⟫ * f i := by
  let g := fun i : ℕ => if h : i < n+1 then f ⟨i,h⟩ else 0
  have hg (i : Fin (n+1)) : g i = f i := by simp only [g,dite_eq_left i.isLt]
  simpa only [←Fin.sum_univ_eq_sum_range,hg,axis_apply,parcel] using
    transport_test (axis_net hJ e) g

theorem parcel_cost (p : ℕ → E) (hJ : net J w = 0) (e : E) :
    ∑ i, ∑ j, parcel J w e i j * ‖p i-p j‖ ≤
      ∑ k ∈ range n, |⟪e,flow Fin.val J w k⟫| * ‖p (k+1)-p k‖ := by
  have hc := transport_chord (axis_net hJ e) p
  unfold parcel
  conv_lhs at hc => simp only [←Fin.sum_univ_eq_sum_range]
  refine hc.trans_eq (sum_congr rfl fun k hk => ?_)
  rw [axis_flow J w e (mem_range.mp hk).le]

end UniqueCFT.Rigidity.Velocity.Circuit
end
