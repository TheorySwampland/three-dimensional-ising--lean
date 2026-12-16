module

public import UniqueCFT.Analysis.OddsLog

/-!
# Chains with uncontrolled gaps

Only a nonempty subset of the transitions needs a quantitative mixing
estimate. Every other step is a nonnegative linear map and leaves the
current bound unchanged. In particular arbitrary gaps can separate the
bands on which the estimates are measured.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

universe u

variable (X : ℕ → Type u) [∀ i, Fintype (X i)]
  (K : ∀ i, X i → X (i + 1) → ℝ) (w : ∀ i, X i → ℝ)

/-- Keep only the observed transitions in the product of excesses.
No normalization or quantitative estimate on the gaps is required. -/
theorem kernelChain_crossRatioBound_selected (m : ℕ) (d : ℕ → ℝ)
    (hK : ∀ i ≤ m, ∀ a b, 0 ≤ K i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b)
    (I : Finset ℕ) (hne : I.Nonempty) (hI : ∀ i ∈ I, i ≤ m)
    (hd : ∀ i ∈ I, 0 ≤ d i) (h : ∀ i ∈ I, CrossRatioBound (K i) (1 + d i)) :
    CrossRatioBound (kernelChain X K w m) (1 + ∏ i ∈ I, d i) := by
  induction m generalizing I with
  | zero =>
    have he : I = {0} := by
      obtain ⟨j, hj⟩ := hne
      have hj₀ := hI j hj
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun hi => Nat.eq_zero_of_le_zero (hI i hi), fun hi => (show i = j by omega) ▸ hj⟩
    subst I
    simpa [kernelChain] using h 0 (Finset.mem_singleton_self _)
  | succ m ih =>
    have hK' : ∀ i ≤ m, ∀ a b, 0 ≤ K i a b := fun i hi => hK i (Nat.le_succ_of_le hi)
    have hw' : ∀ i, 0 < i → i ≤ m → ∀ b, 0 ≤ w i b :=
      fun i hi hi' => hw i hi (Nat.le_succ_of_le hi')
    have hf := kernelChain_nonneg X K w m hK' hw'
    have hw₁ := hw (m + 1) (Nat.succ_pos _) le_rfl
    have hK₁ := hK (m + 1) le_rfl
    rw [kernelChain]
    by_cases hi : m + 1 ∈ I
    · let J := I.erase (m + 1)
      have hJI : J ⊆ I := Finset.erase_subset _ _
      have hJ : ∀ i ∈ J, i ≤ m := by
        intro i hij
        have h₁ := (Finset.mem_erase.mp hij).1
        have h₂ := hI i (hJI hij)
        omega
      have hprod : (∏ i ∈ I, d i) = (∏ i ∈ J, d i) * d (m + 1) :=
        (Finset.prod_erase_mul _ d hi).symm
      rw [hprod]
      rcases J.eq_empty_or_nonempty with he | hj
      · rw [he, Finset.prod_empty, one_mul]
        exact (h _ hi).mapLeft (fun a b => kernelChain X K w m a b * w (m + 1) b)
          (fun a b => mul_nonneg (hf a b) (hw₁ b))
      · have hb := ih hK' hw' J hj hJ (fun i hij => hd i (hJI hij)) (fun i hij => h i (hJI hij))
        exact hb.comp_weighted (h _ hi) hf hK₁
          (Finset.prod_nonneg fun i hij => hd i (hJI hij)) (hd _ hi) _ hw₁
    · have hI' : ∀ i ∈ I, i ≤ m := by
        intro i hij
        have h₁ := hI i hij
        have h₂ : i ≠ m + 1 := fun he => hi (he ▸ hij)
        omega
      have hb := ih hK' hw' I hne hI' hd h
      have ha := hb.mapRight (fun e b => w (m + 1) b * K (m + 1) b e)
        (fun e b => mul_nonneg (hw₁ b) (hK₁ b e))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using ha

/-- Logarithmic endpoint estimate for selected bands with arbitrary gaps.
The constant depends on the number of selected bands, independently of
the number of additional transitions. -/
theorem kernelChain_abs_log_selected [∀ i, Nonempty (X i)] (m : ℕ) (δ : ℕ → ℝ)
    (hK : ∀ i ≤ m, ∀ a b, 0 < K i a b) (hw : ∀ i, 0 < i → i ≤ m → ∀ b, 0 < w i b)
    (I : Finset ℕ) (hne : I.Nonempty) (hI : ∀ i ∈ I, i ≤ m)
    {D : ℝ} (hδ : ∀ i ∈ I, 0 ≤ δ i) (hD : ∀ i ∈ I, δ i ≤ D)
    (h : ∀ i ∈ I, ∀ a a' b b', |Real.log (K i a b) + Real.log (K i a' b') -
      Real.log (K i a b') - Real.log (K i a' b)| ≤ δ i)
    (a a' : X 0) (e e' : X (m + 1)) :
    |Real.log (kernelChain X K w m a e) + Real.log (kernelChain X K w m a' e') -
      Real.log (kernelChain X K w m a e') - Real.log (kernelChain X K w m a' e)| ≤
        Real.exp D ^ I.card * ∏ i ∈ I, δ i := by
  have h₀ : ∀ i ≤ m, ∀ x y, 0 ≤ K i x y := fun i hi x y => (hK i hi x y).le
  have hb := kernelChain_crossRatioBound_selected X K w m (fun i => Real.exp D * δ i) h₀
    (fun i hi hi' b => (hw i hi hi' b).le) I hne hI
    (fun i hi => mul_nonneg (Real.exp_pos _).le (hδ i hi))
    (fun i hi => (CrossRatioBound.of_abs_log (hK i (hI i hi)) (h i hi)).exp_to_linear
      (h₀ i (hI i hi)) (hδ i hi) (hD i hi))
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hb
  exact hb.abs_log_le_excess (kernelChain_pos X K w m hK hw)
    (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Finset.prod_nonneg hδ)) a a' e e'

end UniqueCFT.Mixing
end
