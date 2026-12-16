module

public import UniqueCFT.Entropy.Record.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Replacing a vacuum matrix action by a scalar shell reading

Two positive amplitude vectors supply an oriented matrix element.
Rescaling either vector has no effect. Only the reciprocal overlap
of their normalized versions enters the norm bound.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Matrix Mutual
open scoped Matrix.Norms.L2Operator

variable {U Z : Type*} [Fintype U] {a b a' b' : U → ℝ}

def insertion (B : Matrix U U ℝ) (a b : U → ℝ) : ℝ :=
  (a ⬝ᵥ B *ᵥ b) / (a ⬝ᵥ b)

def vacuumAction (B : Matrix U U ℝ) (p : U → ℝ) (u : U) : ℝ :=
  (B *ᵥ (fun v => Real.sqrt (p v))) u / Real.sqrt (p u)

theorem insertion_scale (B : Matrix U U ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    insertion B (c • a) (d • b) = insertion B a b := by
  simp only [insertion, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [mul_div_mul_left _ _ hd, mul_div_mul_left _ _ hc]

omit [Fintype U] in
private theorem proportional [Nonempty U] (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
    (h : ∀ i j, a i * a' j = a j * a' i) : ∃ c : ℝ, 0 < c ∧ a = c • a' := by
  let j := Classical.arbitrary U
  refine ⟨a j / a' j, div_pos (ha _) (ha' _), funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (ha' j).ne']
  exact h i j

theorem insertion_congr [Nonempty U] (B : Matrix U U ℝ)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, 0 < a' i)
    (hb : ∀ i, 0 < b i) (hb' : ∀ i, 0 < b' i)
    (hl : ∀ i j, a i * a' j = a j * a' i)
    (hr : ∀ i j, b i * b' j = b j * b' i) :
    insertion B a b = insertion B a' b' := by
  obtain ⟨c, hc, rfl⟩ := proportional ha ha' hl
  obtain ⟨d, hd, rfl⟩ := proportional hb hb' hr
  exact insertion_scale B hc.ne' hd.ne'

theorem insertion_le [DecidableEq U] (B : Matrix U U ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hd : 0 < a ⬝ᵥ b) {C : ℝ} (hc : 1 ≤ C * (a ⬝ᵥ b)) :
    |insertion B a b| ≤ C * ‖B‖ := by
  have hn := abs_trace_outer_mul_le hb ha B
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hn
  rw [insertion, abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_right_comm C]
  exact hn.trans (le_mul_of_one_le_left (norm_nonneg B) hc)

theorem insertion_pair [Nonempty U] [Fintype Z] (B : Matrix U U ℝ) (p : U → ℝ)
    (w : Z → U → ℝ) (ha : ∀ u, 0 < a u) (hw : ∀ z u, 0 < w z u)
    (hp : ∀ u, 0 < p u) (hs : ∀ u, ∑ z, w z u = Real.sqrt (p u)) :
    ∑ z, ∑ u, a u * w z u * (vacuumAction B p u - insertion B a (w z)) = 0 := by
  have he (z : Z) : (a ⬝ᵥ w z) * insertion B a (w z) = a ⬝ᵥ B *ᵥ w z := by
    have hd : 0 < a ⬝ᵥ w z :=
      Finset.sum_pos (fun u _ => mul_pos (ha u) (hw z u)) Finset.univ_nonempty
    exact mul_div_cancel₀ _ hd.ne'
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  calc
    _ = a ⬝ᵥ B *ᵥ (fun u => Real.sqrt (p u)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hs, mul_assoc, vacuumAction,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp _)).ne']
    _ = ∑ z, a ⬝ᵥ B *ᵥ w z := by
      have hw' : (fun u => Real.sqrt (p u)) = ∑ z, w z := by
        funext u
        rw [Finset.sum_apply, hs]
      rw [hw', Matrix.mulVec_sum, dotProduct_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul]
      exact (he z).symm

end UniqueCFT.Entropy.Transfer
end
