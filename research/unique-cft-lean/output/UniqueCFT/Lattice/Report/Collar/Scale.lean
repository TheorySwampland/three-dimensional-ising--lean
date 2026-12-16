module

public import UniqueCFT.Lattice.Report.Collar.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform squared loss and small-thickness estimates. The clearance R
is in microscopic lattice units and h is the integer shell thickness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

private lemma normalize {R h : ℕ} {d K : ℝ} (hh : 0 < h) (hr : h ≤ R)
    (hd : ((R / h : ℕ) : ℝ) * d ^ 2 ≤ K) :
    R * d ^ 2 ≤ 2 * K * h := by
  have ha : 1 ≤ R / h := Nat.div_pos hr hh
  have ht := Nat.mul_le_mul_left h ha
  have hg := Nat.mod_add_div R h
  have hm := Nat.mod_lt R hh
  have hb : R ≤ 2 * h * (R / h) := by rw [mul_assoc]; omega
  have hbc : (R : ℝ) ≤ 2 * h * ((R/h : ℕ) : ℝ) := by exact_mod_cast hb
  exact (mul_le_mul_of_nonneg_right hbc (sq_nonneg d)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) h)])

/-- The squared conditional discrepancy is bounded by a constant times
the thickness divided by the clearance. -/
theorem exists_cube_bound (ν : CriticalState) (k : ℕ) :
    ∃ (b : ℕ) (K : ℝ), 1 ≤ b ∧ 0 ≤ K ∧
      ∀ (R r h : ℕ), b ≤ R → 5 * R ≤ 2 * r → h ≤ R → r+h ≤ k * R →
      ∀ B : Finset Site, Apart (layer r h) B (4 * R) →
      R * loss ν.val (layer r h) (box r) B ^ 2 ≤ K * h ∧
      ∀ W : Finset Site, box (r+h+4*R) ⊆ W →
        R * loss ν.val (layer r h) (W \ box (r+h)) B ^ 2 ≤ K * h := by
  obtain ⟨b, K, hb, hk, h⟩ := exists_cube_squared ν k
  refine ⟨b, 2 * K, hb, by positivity, ?_⟩
  intro R r t hr hw ht hd B hp
  rcases t.eq_zero_or_pos with hz | hz
  · subst t
    simp [layer]
  obtain ⟨hi, ho⟩ := h R r t (R/t) hr hw ht hd (Nat.mul_div_le R t) B hp
  exact ⟨normalize hz ht hi, fun W hW => normalize hz ht (ho W hW)⟩

private lemma small {d ε K : ℝ} {N : ℕ} (he : 0 < ε) (h : K < N * ε ^ 2)
    (hd : N * d ^ 2 ≤ K) : d < ε := by
  by_contra! hn
  exact h.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le hn 2) (Nat.cast_nonneg N)).trans hd)

/-- Choose the aspect ratio first, then the required accuracy. The
number of steps N and the lower scale b work uniformly for both sides. -/
theorem exists_cube_small (ν : CriticalState) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (b N : ℕ), 1 ≤ b ∧ 1 ≤ N ∧
      ∀ (R r h : ℕ), b ≤ R → 5 * R ≤ 2 * r → h * N ≤ R → r+h ≤ k * R →
      ∀ B : Finset Site, Apart (layer r h) B (4 * R) →
      loss ν.val (layer r h) (box r) B < ε ∧
      ∀ W : Finset Site, box (r+h+4*R) ⊆ W →
        loss ν.val (layer r h) (W \ box (r+h)) B < ε := by
  obtain ⟨b, K, hb, hk, h⟩ := exists_cube_squared ν k
  obtain ⟨N, hn⟩ := exists_nat_gt (K / ε ^ 2)
  have hn' := (div_lt_iff₀ (sq_pos_of_pos he)).mp hn
  have hn'' : 1 ≤ N := by
    apply Nat.succ_le_of_lt
    exact_mod_cast (div_nonneg hk (sq_nonneg ε)).trans_lt hn
  refine ⟨b, N, hb, hn'', ?_⟩
  intro R r t hr hw ht hd B hp
  have htr : t ≤ R := (Nat.le_mul_of_pos_right _ hn'').trans ht
  obtain ⟨hi, ho⟩ := h R r t N hr hw htr hd ht B hp
  exact ⟨small he hn' hi, fun W hW => small he hn' (ho W hW)⟩

end UniqueCFT.Report.Collar
end
