module

public import UniqueCFT.Entropy.Transfer.Insertion
import UniqueCFT.Entropy.MatrixTraceRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the vacuum action under a multiplicative change of law

The error is independent of the size of the alphabet. Normalizing both
laws to the same mass converts the pairwise odds control into a bound on
the difference of their square roots.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Matrix Mutual
open scoped Matrix.Norms.L2Operator

variable {U : Type*} [Fintype U] (B : Matrix U U ℝ) {p q : U → ℝ} {δ : ℝ}

theorem vacuumAction_smul {s : ℝ} (hs : 0 < s) (p : U → ℝ) :
    vacuumAction B (s • p) = vacuumAction B p := by
  have he : (fun i => Real.sqrt ((s • p) i)) = Real.sqrt s • fun i => Real.sqrt (p i) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hs.le]
  funext i
  rw [vacuumAction, he, mulVec_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, Real.sqrt_mul hs.le,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hs).ne', vacuumAction]

private theorem root_change {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hδ : 0 ≤ δ) (h₁ : x ≤ (1 + δ) * y) (h₂ : y ≤ (1 + δ) * x) :
    |Real.sqrt x - Real.sqrt y| ≤ δ * Real.sqrt y := by
  have upper {r s : ℝ} (hs : 0 ≤ s) (h : r ≤ (1 + δ) * s) :
      Real.sqrt r ≤ (1 + δ) * Real.sqrt s := by
    apply le_trans (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right
      (show 1 + δ ≤ (1 + δ)^2 by nlinarith) hs)))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [abs_le]
  refine ⟨?_, by linarith [upper hy h₁]⟩
  rcases le_total (Real.sqrt x) (Real.sqrt y) with h | h
  · linarith [upper hx h₂, mul_le_mul_of_nonneg_left h hδ]
  · linarith [mul_nonneg hδ (Real.sqrt_nonneg y)]

variable [DecidableEq U]

theorem vacuumAction_error (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hδ : 0 ≤ δ)
    (h₁ : ∀ i, p i ≤ (1 + δ) * q i) (h₂ : ∀ i, q i ≤ (1 + δ) * p i) :
    ∑ i, p i * (vacuumAction B p i - vacuumAction B q i) ^ 2 ≤
      (2 * δ * ‖B‖)^2 * ∑ i, q i := by
  let x := fun i => Real.sqrt (p i)
  let y := fun i => Real.sqrt (q i)
  let d := x - y
  have hd (i) : |d i| ≤ δ * y i :=
    root_change (hp i).le (hq i).le hδ (h₁ i) (h₂ i)
  have hy (i) : y i ^ 2 = q i := Real.sq_sqrt (hq i).le
  have hd' (i) : d i ^ 2 ≤ δ ^ 2 * q i := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    rwa [sq_abs, mul_pow, hy] at h
  have ha (i) :
      p i * (vacuumAction B p i - vacuumAction B q i) ^ 2 ≤
        2 * (B *ᵥ d) i ^ 2 + (2 * δ ^ 2) * (B *ᵥ y) i ^ 2 := by
    have e (r : U → ℝ) (hr : 0 < r i) :
        Real.sqrt (r i) * vacuumAction B r i = (B *ᵥ fun j => Real.sqrt (r j)) i :=
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hr).ne'
    have ex : x i * vacuumAction B p i = (B *ᵥ x) i := e p (hp i)
    have ey : y i * vacuumAction B q i = (B *ᵥ y) i := e q (hq i)
    have hsub : x i * (vacuumAction B p i - vacuumAction B q i) =
        (B *ᵥ d) i - d i * vacuumAction B q i := by
      rw [mul_sub, ex, show d = x - y from rfl, mulVec_sub, Pi.sub_apply, Pi.sub_apply,
        sub_mul, ey]
      ring
    have hb : (d i * vacuumAction B q i)^2 ≤ δ^2 * (B *ᵥ y) i^2 := by
      rw [← ey, mul_pow, mul_pow, hy, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd' i) (sq_nonneg _)
    have hx : x i ^ 2 = p i := Real.sq_sqrt (hp i).le
    rw [← hx, ← mul_pow, hsub]
    nlinarith [sq_nonneg ((B *ᵥ d) i + d i * vacuumAction B q i)]
  have hb := (sq_mulVec_le B d).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd' i)) (sq_nonneg _))
  rw [← Finset.mul_sum] at hb
  have hby := sq_mulVec_le B y
  simp_rw [hy] at hby
  refine (Finset.sum_le_sum (fun i _ => ha i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb zero_le_two)
    (mul_le_mul_of_nonneg_left hby (by positivity))).trans_eq (by ring)

theorem vacuumAction_odds [Nonempty U] (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hδ : 0 ≤ δ) (h : ∀ i j, p i * q j ≤ (1 + δ) * (p j * q i)) :
    ∑ i, p i * (vacuumAction B p i - vacuumAction B q i) ^ 2 ≤
      (2 * δ * ‖B‖)^2 * ∑ i, p i := by
  have hP := Finset.sum_pos (s := Finset.univ) (fun i _ => hp i) Finset.univ_nonempty
  have hQ := Finset.sum_pos (s := Finset.univ) (fun i _ => hq i) Finset.univ_nonempty
  let s := (∑ i, p i) / ∑ i, q i
  have hs : 0 < s := div_pos hP hQ
  have he : ∑ i, (s • q) i = ∑ i, p i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s, div_mul_cancel₀ _ hQ.ne']
  rw [← he, ← vacuumAction_smul B hs q]
  apply vacuumAction_error B hp (fun i => mul_pos hs (hq i)) hδ
  · intro i
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h'
    rw [show s = (∑ i, p i) / ∑ i, q i from rfl,
      div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hQ]
    exact h'
  intro i
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j i)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h'
  rw [show s = (∑ i, p i) / ∑ i, q i from rfl, div_mul_eq_mul_div,
    div_le_iff₀ hQ, mul_assoc]
  exact h'

end UniqueCFT.Entropy.Transfer
end
