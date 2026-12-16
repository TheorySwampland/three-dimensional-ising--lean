module

public import UniqueCFT.Lattice.Mirror.Cover.Estimate

/-! Sum the two-patch comparison first over the inner and outer
boundary covers and then over the heights of their centers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit Filter

variable {ν : CriticalState} {C D : ℝ} {r R M : ℕ} {i : Fin 3}

/-- A cover in the full lattice can be restricted to any finite free box. -/
def ShellCover (M r : ℕ) (i : Fin 3) (P : Finset (Site × ℕ)) : Prop :=
  (∀ x : Site, latticeRadius x = r → 0 < x i →
    ∃ p ∈ P, latticeRadius (x - p.1) ≤ p.2) ∧
  (∀ p ∈ P, Admissible M r i p)

theorem ShellCover.finite {P : Finset (Site × ℕ)} (hc : ShellCover M r i P)
    {N : ℕ} (x : ↥(box N)) (hx : x ∈ upperShell N i r) :
    ∃ p ∈ P, x ∈ patch N p.1 p.2 := by
  obtain ⟨hr, hi⟩ := mem_upperShell.mp hx
  obtain ⟨p, hp, hx'⟩ := hc.1 x.val hr hi
  exact ⟨p, hp, mem_patch.mpr hx'⟩

theorem ShellCover.sum_nonneg {P : Finset (Site × ℕ)} (hc : ShellCover M r i P)
    (ν : CriticalState) : 0 ≤ ∑ p ∈ P, weight ν i p :=
  Finset.sum_nonneg fun p hp => ((hc.2 p hp).weight_pos ν).le

/-- All comparisons can be made simultaneously, since the covers are
finite and fixed before exhaustion. -/
theorem eventually_shell_sum (hC : 0 < C) (hb : PatchBound ν M C)
    (hD : 0 < D) (hd : DifferenceEstimate ν D) (hr : 0 < r) (hR : 2 * r ≤ R)
    {P Q : Finset (Site × ℕ)} (hp : ShellCover M r i P) (hq : ShellCover M R i Q) :
    ∀ᶠ N : ℕ in atTop, disagree (foldedBox N i) (upperShell N i r) (upperShell N i R) ≤
      2 * C * D * density ν R / (R : ℝ) ^ 2 *
        ((∑ p ∈ P, weight ν i p) * ∑ q ∈ Q, weight ν i q) := by
  let T := P ×ˢ Q
  let X (N : ℕ) (t : (Site × ℕ) × (Site × ℕ)) := patch N t.1.1 t.1.2
  let Y (N : ℕ) (t : (Site × ℕ) × (Site × ℕ)) := patch N t.2.1 t.2.2
  let A := 2 * C * D * density ν R / (R : ℝ) ^ 2
  have ht : ∀ᶠ N : ℕ in atTop, ∀ t ∈ T,
      disagree (foldedBox N i) (X N t) (Y N t) ≤ A * (weight ν i t.1 * weight ν i t.2) := by
    apply (eventually_all_finset _).mpr
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_product.mp ht
    exact eventually_pair hC hb hD hd hr hR (hp.2 _ ht₁) (hq.2 _ ht₂)
  filter_upwards [ht] with N hN
  have hc (x : ↥(box N)) (hx : x ∈ upperShell N i r) (y : ↥(box N))
      (hy : y ∈ upperShell N i R) : ∃ t ∈ T, x ∈ X N t ∧ y ∈ Y N t := by
    obtain ⟨p, hp, hx⟩ := hp.finite x hx
    obtain ⟨q, hq, hy⟩ := hq.finite y hy
    exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hx, hy⟩
  refine (disagree_le_cover _ _ _ _ hc).trans ((Finset.sum_le_sum hN).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_product]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, A]

/-- Cancellation of the two powers of the outer radius and the square
root of the outer density. -/
theorem product_cost {B : ℝ} (hr : 0 < r) (hR : 0 < R) :
    2 * C * D * density ν R / (R : ℝ)^2 *
      (B * r / Real.sqrt (density ν r) * (B * R / Real.sqrt (density ν R))) =
      (2 * C * D * B ^ 2) * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r) := by
  have h₁ := density_pos ν hr
  have h₂ := density_pos ν hR
  rw [Real.sqrt_div h₂.le]
  field_simp
  rw [Real.sq_sqrt h₂.le]
  ring

theorem exists_disagree_shell_of_estimate (hC : 0 < C) (hb : PatchBound ν M C)
    (hD : 0 < D) (hd : DifferenceEstimate ν D) :
    ∃ A : ℝ, 0 < A ∧ ∀ r R : ℕ, 0 < r → 2 * r ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, disagree (foldedBox N i) (upperShell N i r) (upperShell N i R) ≤
        A * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨B, hB, hP⟩ := exists_patch_cover ν (4 * (M + 1)) (by positivity)
  refine ⟨2 * C * D * B ^ 2, by positivity, ?_⟩
  intro r R hr hR i
  have hR' : 0 < R := by omega
  obtain ⟨P, hp₁, hp₂, hp₃⟩ := hP r hr i
  obtain ⟨Q, hq₁, hq₂, hq₃⟩ := hP R hR' i
  have hp : ShellCover M r i P := ⟨hp₁, hp₂⟩
  have hq : ShellCover M R i Q := ⟨hq₁, hq₂⟩
  filter_upwards [eventually_shell_sum hC hb hD hd hr hR hp hq] with N hN
  have hpos := density_pos ν hR'
  rw [← product_cost hr hR']
  exact hN.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hp₃ hq₃ (hq.sum_nonneg ν) (by positivity)) (by positivity))

end UniqueCFT.Mirror.Cover
end
