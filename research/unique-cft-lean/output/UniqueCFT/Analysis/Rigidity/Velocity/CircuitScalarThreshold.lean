module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitScalar
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTruncate
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncate each coordinate only outside the union of all projected
short chords. This leaves their work unchanged while charging a
uniform multiple of the threshold to every long chord. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n N : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {B : OrthonormalBasis ι ℝ E}

theorem MonotoneWork.short (h : MonotoneWork B p J w) (hn : net J w = 0)
    (hw : size w ≤ N) (r : ι) (t : ℝ) (ht : 0 ≤ t) :
    let s := Circuit.gaps (sites Fin.val w);
    -((N:ℝ)^2*t * ∑ q ∈ s.filter (fun q => t < ‖chord p q‖), ‖flow Fin.val J w q.1‖) ≤
      ∑ q ∈ s.filter (fun q => ‖chord p q‖ ≤ t),
        ⟪flow Fin.val J w q.1,B r⟫ * ⟪B r,chord p q⟫ := by
  intro s
  let S := s.filter (fun q => ‖chord p q‖ ≤ t)
  let T := s.filter (fun q => t < ‖chord p q‖)
  let x := fun i => ⟪B r,p i⟫
  have hcard : (S.card:ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (card_filter_le _ _).trans (gaps_card_le_sq Fin.val hw)
  have hd (q) (hq : q ∈ S) : |x q.2 - x q.1| ≤ t := by
    rw [show x q.2-x q.1 = ⟪B r,chord p q⟫ from (inner_sub_right _ _ _).symm]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [B.orthonormal.1 r,one_mul]
    exact (mem_filter.mp hq).2
  obtain ⟨φ,hφ,he,hb⟩ := truncate S (fun q => x q.1) (fun q => x q.2) ht hd
  let a := fun q : ℕ × ℕ => ⟪flow Fin.val J w q.1,B r⟫ * (φ (x q.2)-φ (x q.1))
  have hh : 0 ≤ ∑ q ∈ s, a q := h.gaps hn r φ hφ
  have hs : ∑ q ∈ S, a q =
      ∑ q ∈ S, ⟪flow Fin.val J w q.1,B r⟫ * ⟪B r,chord p q⟫ := by
    refine sum_congr rfl fun q hq => ?_
    dsimp only [a]
    rw [he _ hq,chord,inner_sub_right]
  have hu : ∑ q ∈ T, a q ≤ (N:ℝ)^2*t * ∑ q ∈ T, ‖flow Fin.val J w q.1‖ := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => (le_abs_self _).trans ?_
    dsimp only [a]
    rw [abs_mul,mul_comm]
    refine mul_le_mul ((hb _ _).trans (mul_le_mul_of_nonneg_right hcard ht))
      ((abs_real_inner_le_norm _ _).trans_eq ?_) (abs_nonneg _) (by positivity)
    rw [B.orthonormal.1 r,mul_one]
  have hsplit : (∑ q ∈ S, a q) + ∑ q ∈ T, a q = ∑ q ∈ s, a q := by
    simpa only [not_le,S,T] using sum_filter_add_sum_filter_not s (fun q => ‖chord p q‖ ≤ t) a
  rw [← hsplit,hs] at hh
  exact neg_le_iff_add_nonneg.mpr (hh.trans (add_le_add le_rfl hu))

theorem MonotoneWork.threshold (h : MonotoneWork B p J w) (hn : net J w = 0)
    (hw : size w ≤ N) :
    Threshold p J w ((Fintype.card ι:ℝ)*(N:ℝ)^2) := by
  intro t ht _
  have hh := sum_le_sum (s := univ) fun r _ => h.short hn hw r t ht
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,sum_comm] at hh
  simp only [B.sum_inner_mul_inner] at hh
  rw [zero_add]
  convert hh using 1
  ring

end UniqueCFT.Rigidity.Velocity.Circuit
end
