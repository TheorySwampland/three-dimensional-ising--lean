module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

import Mathlib.Combinatorics.SetFamily.FourFunctions
import NonzeroQFT.SelectionAssociationWeight

/-! Positive association of monotone observables in a finite free Ising box. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- FKG for arbitrary real-valued increasing observables. -/
theorem sum_mul_le_of_logSupermodular {P : Type*} [Fintype P] [DistribLattice P] [OrderBot P]
    {W A B : P → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hlog : ∀ x y, W x * W y ≤ W (x ⊓ y) * W (x ⊔ y))
    (hA : Monotone A) (hB : Monotone B) :
    (∑ p, A p * W p) * (∑ p, B p * W p) ≤ (∑ p, W p) * ∑ p, (A p * B p) * W p := by
  classical
  let Z : ℝ := ∑ p, W p
  let total (H : P → ℝ) : ℝ := ∑ p, H p * W p
  let f (p : P) : ℝ := A p - A ⊥
  let g (p : P) : ℝ := B p - B ⊥
  have hFKG : total f * total g ≤ Z * total (fun p => f p * g p) :=
    by simpa only [total, Z, mul_comm] using
      fkg f g W hW
        (fun _ => sub_nonneg.mpr (hA bot_le)) (fun _ => sub_nonneg.mpr (hB bot_le))
        (fun _ _ h => sub_le_sub_right (hA h) _) (fun _ _ h => sub_le_sub_right (hB h) _) hlog
  have hshift (H : P → ℝ) : total (fun p => H p - H ⊥) = total H - H ⊥ * Z := by
    simp only [total, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Z]
  have hprod : total (fun p => f p * g p) =
      total (fun p => A p * B p) - B ⊥ * total A - A ⊥ * total B + (A ⊥ * B ⊥) * Z := by
    have hterm (p : P) : (f p * g p) * W p =
        (A p * B p) * W p - B ⊥ * (A p * W p) - A ⊥ * (B p * W p) +
          (A ⊥ * B ⊥) * W p := by
      dsimp [f, g]
      ring
    simp only [total, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Z]
  rw [hprod] at hFKG
  dsimp only [f, g] at hFKG
  rw [hshift, hshift] at hFKG
  change total A * total B ≤ Z * total (fun p => A p * B p)
  linear_combination hFKG

/-- The finite free Gibbs law satisfies the FKG inequality for increasing real observables. -/
theorem boxExpectation_mul_le_of_monotone {r : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {F G : BoxConfig r → ℝ} (hF : Monotone F) (hG : Monotone G) :
    boxExpectation r β .free F * boxExpectation r β .free G ≤
      boxExpectation r β .free (fun σ => F σ * G σ) := by
  classical
  have hW (σ : BoxConfig r) : 0 < weight β .free σ := Real.exp_pos _
  have hZ : 0 < ∑ σ : BoxConfig r, weight β .free σ :=
    Finset.sum_pos (fun σ _ => hW σ) Finset.univ_nonempty
  have hsum := sum_mul_le_of_logSupermodular (fun σ => (hW σ).le)
    (free_weight_logSupermodular hβ) hF hG
  rw [boxExpectation, boxExpectation, boxExpectation, div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2
  simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hsum hZ.le

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
