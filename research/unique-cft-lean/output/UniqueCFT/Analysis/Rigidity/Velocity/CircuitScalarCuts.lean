module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitScalar
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAbel
import Mathlib.Tactic.Linarith

/-! The monotone scalar tests on a balanced packet are equivalent
to signed half-line tests in the chosen orthonormal coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {B : OrthonormalBasis ι ℝ E}

theorem monotoneWork_of_cuts (hn : net J w = 0)
    (hc : ∀ r t, 0 ≤ ∑ i ∈ univ.filter (fun i : Fin (n+1) => ⟪B r,p i⟫ ≤ t),
      w i * ⟪J i,B r⟫) : MonotoneWork B p J w := by
  intro r φ hφ
  let d (i : Fin (n+1)) := ⟪B r,p i⟫
  let a (i : Fin (n+1)) := w i * ⟪J i,B r⟫
  have hz : ∑ i, a i = 0 := by
    simpa only [net,a,sum_inner,real_inner_smul_left,inner_zero_left]
      using congrArg (fun x => ⟪x,B r⟫) hn
  obtain ⟨j,_,hm⟩ := exists_max_image univ d univ_nonempty
  have hp := prefix_sum_nonneg univ d a (fun i => φ (d j)-φ (d i))
    (fun i hi => sub_nonneg.mpr (hφ (hm _ hi)))
    (fun _ _ _ _ h => sub_le_sub le_rfl (hφ h)) (fun t _ => hc r t)
  simp only [sub_mul,sum_sub_distrib,←mul_sum,hz,mul_zero,zero_sub,neg_nonneg] at hp
  simpa only [a,d,mul_comm (φ _)] using hp

theorem MonotoneWork.cuts (h : MonotoneWork B p J w) (r : ι) (t : ℝ) :
    0 ≤ ∑ i ∈ univ.filter (fun i : Fin (n+1) => ⟪B r,p i⟫ ≤ t), w i * ⟪J i,B r⟫ := by
  let φ := fun x : ℝ => if x ≤ t then (-1:ℝ) else 0
  have hφ : Monotone φ := by
    intro x y hxy
    unfold φ
    split_ifs <;> linarith
  have ht := h r φ hφ
  rw [← neg_nonpos,sum_filter,← sum_neg_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ht
  unfold φ
  split <;> simp

end UniqueCFT.Rigidity.Velocity.Circuit
end
