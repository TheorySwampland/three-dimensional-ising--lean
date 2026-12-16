module

public import UniqueCFT.Analysis.ConcavePowerSum
public import UniqueCFT.Lattice.ExternalField.SurfaceEstimate
import Mathlib.Tactic.Positivity

/-!
# Averaging over separated surfaces

The count of patches enters with exponent `1 - η`, while the bulk
sum enters with exponent `η`. Spacing the surfaces controls overlap
even when the receiving regions are fixed enlargements of the patches.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {D : Finset Site} {o : Site} {s K : ℕ} {I : Finset ℕ}
    {P : ℕ → Finset ↥D} {F : ↥D → ℝ} {η κ α A B M : ℝ}

/-- Jensen's inequality over all patches on all selected surfaces.
The bulk sum is taken only once. -/
theorem surface_rpow_sum (q : ℕ) (hK : 1 ≤ K) (hc : I.card ≤ K)
    (hnet : ∀ t ∈ I, SurfaceNet D o t s (P t)) (ht : ∀ t ∈ I, t ≤ K * s)
    (hgap : ∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hF : ∀ x, 0 ≤ F x) (hB : ∑ x, F x ≤ B) :
    (∑ t ∈ I, ∑ p ∈ P t, (∑ x ∈ inside D p.val (q * s), F x) ^ η) ≤
      (810 * (K : ℝ) ^ 3) ^ (1 - η) * ((2 * (q : ℝ) + 1) ^ 3 * B) ^ η := by
  have hd : (I : Set ℕ).PairwiseDisjoint P := by
    intro t ht u hu hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_surface.mp ((hnet _ ht).subset hx)).symm.trans
      (mem_surface.mp ((hnet _ hu).subset hy)))
  let W := fun p : ↥D => ∑ x ∈ inside D p.val (q * s), F x
  have hw : ∀ p ∈ I.biUnion P, 0 ≤ W p := fun p _ => Finset.sum_nonneg fun x _ => hF x
  have hcard : ((I.biUnion P).card : ℝ) ≤ 810 * (K : ℝ) ^ 3 := by
    exact_mod_cast surface_union_card hnet hK hc ht
  have hsum : ∑ p ∈ I.biUnion P, W p ≤ (2 * (q : ℝ) + 1) ^ 3 * B :=
    ((spaced_surface_union hnet hgap).sum_overlap q F hF).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  have h := sum_rpow_le_count _ W hη hη' hw hcard hsum
  rw [Finset.sum_biUnion hd] at h
  exact h

/-- The deterministic arithmetic in the one-band gain. In applications
`M` is the mean log cross ratio and `F` is the mean single-site hit
probability divided by the volume scale. -/
theorem surface_mean_power (q : ℕ) (hK : 1 ≤ K) (hκ : 0 < κ)
    (hl : κ * (K : ℝ) ≤ I.card) (hc : I.card ≤ K)
    (hnet : ∀ t ∈ I, SurfaceNet D o t s (P t)) (ht : ∀ t ∈ I, t ≤ K * s)
    (hgap : ∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ x, 0 ≤ F x) (hbulk : ∑ x, F x ≤ B * (K : ℝ) ^ (3 / 2 : ℝ)) (hM : 0 ≤ M)
    (hm : ∀ t ∈ I, M ≤ A * (K : ℝ) ^ (-α) *
      ∑ p ∈ P t, (∑ x ∈ inside D p.val (q * s), F x) ^ η) :
    M ≤ (A / κ * (810 : ℝ) ^ (1 - η) * ((2 * (q : ℝ) + 1) ^ 3 * B) ^ η) *
      (K : ℝ) ^ (1 / 2 - α + 3 * (1 - η) / 2) := by
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  apply report_power_bound hK' hκ (by norm_num) (by positivity)
  have h := Finset.sum_le_sum hm
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  refine ((mul_le_mul_of_nonneg_right hl hM).trans h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_assoc] using surface_rpow_sum q hK hc hnet ht hgap hη hη' hF hbulk

end UniqueCFT.Mixing
end
