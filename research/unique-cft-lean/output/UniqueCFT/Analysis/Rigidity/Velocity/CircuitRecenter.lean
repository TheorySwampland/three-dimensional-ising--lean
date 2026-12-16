module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPacked
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take a fraction of each packet to the right endpoint. The cost
of that fraction is removed from the previous packet's bill. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}

variable {d : ℕ → ℝ} {n a b : ℕ} {z : ι → ℕ} {v : ι → E}
    {w r : ι → ℝ} {D : ℝ}

theorem recenter (hd : ∀ k, 0 ≤ d k) (hab : a ≤ b) (hb : b ≤ n)
    (z : ι → ℕ) (v : ι → E) (r : ι → ℝ) (u : J → ι → ℝ)
    {t : J → ℕ} (ht : ∀ j, t j ∈ Icc a b)
    {s : J → ℝ} (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) :
    move d n z v (r+combine u s) b +
       (∑ j, move d n z v ((1-s j) • u j) (t j)) ≤
    move d n z v r b + (∑ j, move d n z v (u j) (t j)) +
      span d a b * ∑ j, s j * ‖net v (u j)‖ := by
  have h := move_combine hd n z v u (fun _ => b) (fun j => (hs j).1) b
  rw [move_single (fun _ _ => rfl),add_zero] at h
  have h' := (move_add hd n z v r (combine u s) b).trans (add_le_add le_rfl h)
  apply (add_le_add h' le_rfl).trans
  rw [add_assoc,add_assoc,add_le_add_iff_left,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := move_change (fun k _ => hd k) hb (mem_Icc.mpr ⟨hab,le_rfl⟩)
    (ht j) z v (u j)
  rw [move_smul d n z v (sub_nonneg.mpr (hs j).2)]
  linarith only [mul_le_mul_of_nonneg_left he (hs j).1]

omit [Fintype ι] in
theorem recenter_sum (u : J → ι → ℝ) (r : ι → ℝ) (s : J → ℝ) :
    r+combine u s+(∑ j, (1-s j) • u j) = r+∑ j, u j := by
  rw [add_assoc,combine,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← add_smul,add_sub_cancel,one_smul]


end UniqueCFT.Rigidity.Velocity.Circuit
end
