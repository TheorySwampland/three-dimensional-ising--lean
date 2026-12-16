module

public import UniqueCFT.Lattice.Record.Odds
public import UniqueCFT.Lattice.ExternalField.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the cost of a growing separating shell

At height comparable to h the number of patches is bounded by a constant
times 1 + L/h. Dyadic grouping gives a total logarithmic cost of order
1 + L/a, uniformly in the box, the background field and any further pins.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Record.BackgroundBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing

variable {n : ℕ} {S T : Finset ↥(box n)} {C D : ℝ}

lemma enlarge (h : BackgroundBound S T C) (hcd : C ≤ D) : BackgroundBound S T D :=
  ⟨h.1.trans hcd, fun g => (h.2 g).mono (blockWeight_nonneg _ _ _ _) hcd⟩

/-- Pins need not lie outside either observed block. -/
lemma conditioned (h : BackgroundBound S T C) (g : ↥(box n) → ℝ)
    (U : Finset ↥(box n)) (w : ↥U → Bool) :
    CrossRatioBound (pinnedBlockWeight (boxJ n) g S T U w) C :=
  crossRatioBound_pinnedBlockWeight _ g S T U w h.2

lemma of_log_cover {ι : Type*} (hst : Disjoint S T) (I : Finset ι)
    (P : ι → Finset ↥(box n)) (cost : ι → ℝ)
    (hp : ∀ i ∈ I, P i ⊆ S) (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, BackgroundBound (P i) T (Real.exp (cost i))) :
    BackgroundBound S T (Real.exp (∑ i ∈ I, cost i)) := by
  refine ⟨Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun i hi =>
    Real.one_le_exp_iff.mp (h i hi).1), fun g => ?_⟩
  rw [Real.exp_sum]
  exact crossRatioBound_of_cover (boxJ n) g S T hst I P (fun i => Real.exp (cost i))
    hp hcov (fun _ _ => (Real.exp_pos _).le) fun i hi => (h i hi).2

private lemma dyadic_layer {a z : ℝ} (hz : a ≤ z) (N : ℕ)
    (hN : z < a * 2 ^ N) :
    ∃ k ∈ Finset.range N, a * 2 ^ k ≤ z ∧ z < 2 * (a * 2 ^ k) := by
  induction N with
  | zero => simp at hN; exact (hz.not_gt hN).elim
  | succ N ih =>
    rcases lt_or_ge z (a * 2 ^ N) with h | h
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hk'⟩
    · exact ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self _), h, hN.trans_eq (by ring)⟩

private lemma dyadic_cost (L a : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 + L / (a * 2 ^ k)) =
      N + 2 * (L / a) - 2 * (L / (a * 2 ^ N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ, ← mul_assoc,
      ← div_div]
    ring

/-- The layer parameter can be any marker in `[a, L + 14a]`. In the shell
application it equals the distance budget at height zero plus the height. -/
theorem of_dyadic_layers (hst : Disjoint S T) {L a : ℝ} (hL : 0 ≤ L)
    (ha : 0 < a) (hC : 0 ≤ C) (height : ↥(box n) → ℝ)
    (hr : ∀ i ∈ S, a ≤ height i ∧ height i ≤ L + 14 * a)
    (hlayer : ∀ h : ℝ, a ≤ h → ∀ P : Finset ↥(box n), P ⊆ S →
      (∀ i ∈ P, h ≤ height i ∧ height i < 2 * h) →
      BackgroundBound P T (Real.exp (C * (1 + L / h)))) :
    BackgroundBound S T (Real.exp ((15 * C) * (1 + L / a))) := by
  let N := ⌊L / a⌋₊ + 15
  let P (k : ℕ) := S.filter fun i => a * 2 ^ k ≤ height i ∧ height i < 2 * (a * 2 ^ k)
  have hn₁ : L / a + 14 < (N : ℝ) := by
    unfold N
    push_cast
    linarith only [Nat.lt_floor_add_one (L / a)]
  have hn₂ : (N : ℝ) ≤ L / a + 15 := by
    unfold N
    push_cast
    exact add_le_add_left (Nat.floor_le (div_nonneg hL ha.le)) _
  have hn₃ : L + 14 * a < a * 2 ^ N := by
    have hz := hn₁.trans (show (N : ℝ) < 2 ^ N by exact_mod_cast Nat.lt_two_pow_self)
    have hx := mul_lt_mul_of_pos_right hz ha
    rw [add_mul, div_mul_cancel₀ _ ha.ne', mul_comm _ a] at hx
    linarith only [hx]
  have hp : ∀ k ∈ Finset.range N, P k ⊆ S := fun _ _ => Finset.filter_subset _ _
  have hcov : ∀ i ∈ S, ∃ k ∈ Finset.range N, i ∈ P k := by
    intro i hi
    obtain ⟨k, hk, hki⟩ := dyadic_layer (hr i hi).1 N ((hr i hi).2.trans_lt hn₃)
    exact ⟨k, hk, Finset.mem_filter.mpr ⟨hi, hki⟩⟩
  have h : ∀ k ∈ Finset.range N, BackgroundBound (P k) T
      (Real.exp (C * (1 + L / (a * 2 ^ k)))) := by
    intro k hk
    apply hlayer _ (le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))) (P k) (hp k hk)
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  refine (of_log_cover hst (Finset.range N) P (fun k => C * (1 + L / (a * 2 ^ k)))
    hp hcov h).enlarge (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum, dyadic_cost]
  have hsum : (N : ℝ) + 2 * (L / a) - 2 * (L / (a * 2 ^ N)) ≤ 15 * (1 + L / a) := by
    have h₁ := div_nonneg hL ha.le
    have h₂ : 0 ≤ L / (a * 2 ^ N) := by positivity
    linarith only [hn₂, h₁, h₂]
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)

end UniqueCFT.Record.BackgroundBound

end
