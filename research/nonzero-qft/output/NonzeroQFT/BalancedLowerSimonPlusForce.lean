module

public import NonzeroQFT.SelectionAssociationFinite

/-! Conditioning an Ising plus box on exterior spins fixed to plus. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators Classical

private theorem plus_spin_modular {r : ℕ} (σ τ : BoxConfig r) (x : ↥(box r)) :
    localSpin .plus σ x.val + localSpin .plus τ x.val =
      localSpin .plus (σ ⊓ τ) x.val + localSpin .plus (σ ⊔ τ) x.val := by
  cases hs : σ x <;> cases ht : τ x <;>
    simp [localSpin, x.property, Pi.inf_apply, Pi.sup_apply, hs, ht, add_comm]

private theorem plus_bond_supermodular {r : ℕ} (σ τ : BoxConfig r)
    (x : ↥(box r)) (y : Site) :
    localSpin .plus σ x.val * localSpin .plus σ y +
        localSpin .plus τ x.val * localSpin .plus τ y ≤
      localSpin .plus (σ ⊓ τ) x.val * localSpin .plus (σ ⊓ τ) y +
        localSpin .plus (σ ⊔ τ) x.val * localSpin .plus (σ ⊔ τ) y := by
  by_cases hy : y ∈ box r
  · simp only [localSpin, dite_eq_left x.property, dite_eq_left hy, Pi.inf_apply, Pi.sup_apply]
    let spin (b : Bool) : ℝ := if b then 1 else -1
    have h (a b c d : Bool) : spin a * spin b + spin c * spin d ≤
        spin (a ⊓ c) * spin (b ⊓ d) + spin (a ⊔ c) * spin (b ⊔ d) := by
      cases a <;> cases b <;> cases c <;> cases d <;>
        norm_num [spin, Bool.inf_eq_band, Bool.sup_eq_bor]
    exact h (σ x) (σ ⟨y, hy⟩) (τ x) (τ ⟨y, hy⟩)
  · simpa [localSpin, hy, x.property] using (plus_spin_modular σ τ x).le

private theorem plus_weight_logSupermodular {r : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (σ τ : BoxConfig r) :
    weight β .plus σ * weight β .plus τ ≤
      weight β .plus (σ ⊓ τ) * weight β .plus (σ ⊔ τ) := by
  simp only [weight, ← Real.exp_add, ← mul_add, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hβ
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro i _
  set y := x.val - Pi.single i 1
  have hneg (ρ : BoxConfig r) :
      (if y ∈ box r then 0 else localSpin .plus ρ y) =
        (if y ∈ box r then 0 else 1) := by
    by_cases hy : y ∈ box r <;> simp [hy, localSpin]
  simp only [hneg, mul_add]
  linear_combination plus_bond_supermodular σ τ x (x.val + Pi.single i 1) +
    (if y ∈ box r then 0 else (1 : ℝ)) * plus_spin_modular σ τ x

/-- Conditioning a finite plus box to be plus on any set of sites increases
the expected spin at every site of the box. -/
theorem plus_condition_le {r : ℕ} {β : ℝ} (hβ : 0 ≤ β) (w : ↥(box r))
    (D : Set ↥(box r)) :
    boxExpectation r β .plus (fun σ => localSpin .plus σ w.val) ≤
      (∑ σ ∈ (Finset.univ.filter fun σ : BoxConfig r => ∀ i ∈ D, σ i = true),
        localSpin .plus σ w.val * weight β .plus σ) /
        ∑ σ ∈ (Finset.univ.filter fun σ : BoxConfig r => ∀ i ∈ D, σ i = true),
          weight β .plus σ := by
  let W : BoxConfig r → ℝ := weight β .plus
  let A : BoxConfig r → ℝ := fun σ => localSpin .plus σ w.val
  let P (σ : BoxConfig r) : Prop := ∀ i ∈ D, σ i = true
  let B (σ : BoxConfig r) : ℝ := if P σ then 1 else 0
  have hA : Monotone A := by
    intro σ τ h
    have hw := h w
    cases hs : σ w <;> cases ht : τ w <;> norm_num [A, localSpin, w.property, hs, ht] at hw ⊢
    exact (by decide : ¬ true ≤ false) hw
  have hB : Monotone B := by
    intro σ τ h
    by_cases hs : P σ
    · have ht : P τ := by
        intro i hi
        have hle := h i
        rw [hs i hi] at hle
        exact le_antisymm le_top hle
      simp [B, hs, ht]
    · by_cases ht : P τ <;> simp [B, hs, ht]
  have hW (σ : BoxConfig r) : 0 < W σ := Real.exp_pos _
  have hZ : 0 < ∑ σ, W σ := Finset.sum_pos (fun σ _ => hW σ) Finset.univ_nonempty
  have hZD : 0 < ∑ σ ∈ Finset.univ.filter P, W σ :=
    Finset.sum_pos (fun σ _ => hW σ) ⟨fun _ => true, by simp [P]⟩
  have hsumB : (∑ σ, B σ * W σ) = ∑ σ ∈ Finset.univ.filter P, W σ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    change B σ * W σ = if P σ then W σ else 0
    by_cases h : P σ <;> simp only [B, h, ite_true, ite_false, one_mul, zero_mul]
  have hsumAB : (∑ σ, (A σ * B σ) * W σ) =
      ∑ σ ∈ Finset.univ.filter P, A σ * W σ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    change (A σ * B σ) * W σ = if P σ then A σ * W σ else 0
    by_cases h : P σ <;> simp only [B, h, ite_true, ite_false, mul_one, mul_zero, zero_mul]
  have hFKG := sum_mul_le_of_logSupermodular (fun σ => (hW σ).le)
    (plus_weight_logSupermodular hβ) hA hB
  rw [hsumB, hsumAB, mul_comm (∑ σ, W σ)] at hFKG
  exact (div_le_div_iff₀ hZ hZD).2 hFKG

end ConstructiveQFT.Model.Ising3D.ScalingLimit
