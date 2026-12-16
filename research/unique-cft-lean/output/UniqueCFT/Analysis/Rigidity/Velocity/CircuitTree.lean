module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitJoin
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recursive splitting on occupied endpoints. The constants only
depend on the number of occupied atoms and the final slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


universe u

theorem tree (h : ∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) (N : ℕ) (hK : 1 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ {ι : Type u} [Fintype ι]
      (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (a b : ℕ),
      (∀ k, 0 ≤ d k) → (∀ i, 0 ≤ w i) → size w ≤ N → Span z w a b → b ≤ n →
      Ready P L K d n z v w a b (C*fund d n z (P ∘ v) w a b) := by
  induction N generalizing K with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro ι hι d n z v w a b hd hw hm hs hb
    obtain ⟨j,hj,_⟩ := hs.left
    exact False.elim ((not_lt_of_ge hm) (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩))
  | succ N ih =>
    obtain ⟨C,hC,hc⟩ := ih (show 1 ≤ 16*K by linarith only [hK])
    have hp := zero_lt_one.trans_le hK
    refine ⟨(C+50*K)*(10*((N:ℝ)+1)),by positivity,?_⟩
    intro ι hι d n z v w a b hd hw hm hs hb
    rcases hs.le.eq_or_lt with rfl|hab
    · exact ready_single h hK hd hs hw hb v (by positivity)
    obtain ⟨u,t,l,r,he,hu,ht,h₁,h₂,h₃,h₄,ha,hl,hr,hb'⟩ :=
      fund_split (fun k _ => hd k) hw hm hs hab hb (P ∘ v)
    have hl' := hl.le.trans (hr.trans hb)
    have H := hc d n z v u a l hd hu h₁ h₃ hl'
    have H' := hc d n z v t r b hd ht h₂ h₄ hb
    have H₀ := H.join H' h hK hd ha hl.le hr hb
    rw [← he] at H₀
    apply H₀.mono
    have h₅ := fund_nonneg (fun k _ => hd k) hl' z (P ∘ v) u a
    have h₆ := fund_nonneg (fun k _ => hd k) hb z (P ∘ v) t r
    have h₇ := span_nonneg (fun k _ => hd k) hb a
    rw [mul_assoc (C+50*K)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ C+50*K))
    rw [← mul_add]
    exact (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (add_nonneg h₅ h₆))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))).trans_eq
        (mul_add _ _ _).symm

end UniqueCFT.Rigidity.Velocity.Circuit
end
