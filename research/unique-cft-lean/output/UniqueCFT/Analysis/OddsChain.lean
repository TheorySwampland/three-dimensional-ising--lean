module

public import UniqueCFT.Analysis.OddsComposition

/-!
# Chains of finite transition tables

The state spaces may change at each step. Internal states carry arbitrary
nonnegative weights. A chain with `m` internal states uses `m + 1` tables.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

universe u

variable (X : ℕ → Type u) [∀ i, Fintype (X i)]
  (P : ∀ i, X i → X (i + 1) → ℝ) (w : ∀ i, X i → ℝ)

/-- Endpoint weights after summing out all internal states. Any weights
at the two endpoints can be added separately by `CrossRatioBound.reweight`. -/
def kernelChain : ∀ m : ℕ, X 0 → X (m + 1) → ℝ
  | 0 => P 0
  | m + 1 => fun a e =>
    ∑ b, kernelChain m a b * w (m + 1) b * P (m + 1) b e

theorem kernelChain_nonneg (m : ℕ)
    (hP : ∀ i ≤ m, ∀ a b, 0 ≤ P i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b) :
    ∀ a e, 0 ≤ kernelChain X P w m a e := by
  induction m with
  | zero => exact hP 0 le_rfl
  | succ m ih =>
    intro a e
    have h := ih (fun i hi => hP i (Nat.le_succ_of_le hi))
      (fun i hi hi' => hw i hi (Nat.le_succ_of_le hi'))
    rw [kernelChain]
    exact Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (h a b) (hw _ (Nat.succ_pos _) le_rfl b)) (hP _ le_rfl b e)

theorem kernelChain_pos [∀ i, Nonempty (X i)] (m : ℕ)
    (hP : ∀ i ≤ m, ∀ a b, 0 < P i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 < w i b) :
    ∀ a e, 0 < kernelChain X P w m a e := by
  induction m with
  | zero => exact hP 0 le_rfl
  | succ m ih =>
    intro a e
    have h := ih (fun i hi => hP i (Nat.le_succ_of_le hi))
      (fun i hi hi' => hw i hi (Nat.le_succ_of_le hi'))
    rw [kernelChain]
    exact Finset.sum_pos (fun b _ =>
      mul_pos (mul_pos (h a b) (hw _ (Nat.succ_pos _) le_rfl b)) (hP _ le_rfl b e))
      Finset.univ_nonempty

/-- Excesses of the one-step cross ratios multiply along an inhomogeneous
chain, including arbitrary nonnegative tilts on the internal states. -/
theorem kernelChain_crossRatioBound (m : ℕ) (d : ℕ → ℝ)
    (hP : ∀ i ≤ m, ∀ a b, 0 ≤ P i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b)
    (hd : ∀ i ≤ m, 0 ≤ d i) (h : ∀ i ≤ m, CrossRatioBound (P i) (1 + d i)) :
    CrossRatioBound (kernelChain X P w m) (1 + ∏ i ∈ Finset.range (m + 1), d i) := by
  induction m with
  | zero => simpa [kernelChain] using h 0 le_rfl
  | succ m ih =>
    have hP' : ∀ i ≤ m, ∀ a b, 0 ≤ P i a b := fun i hi => hP i (Nat.le_succ_of_le hi)
    have hw' : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b :=
      fun i hi hi' => hw i hi (Nat.le_succ_of_le hi')
    have hf := ih hP' hw' (fun i hi => hd i (Nat.le_succ_of_le hi))
      (fun i hi => h i (Nat.le_succ_of_le hi))
    rw [kernelChain, Finset.prod_range_succ]
    exact hf.comp_weighted (h _ le_rfl) (kernelChain_nonneg X P w m hP' hw')
      (hP _ le_rfl) (Finset.prod_nonneg fun i hi => hd i (Finset.mem_range.mp hi).le)
      (hd _ le_rfl) _ (hw _ (Nat.succ_pos _) le_rfl)

end UniqueCFT.Mixing
end
