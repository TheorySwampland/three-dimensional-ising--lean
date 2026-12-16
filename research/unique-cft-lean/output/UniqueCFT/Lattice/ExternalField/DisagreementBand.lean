module

public import UniqueCFT.Lattice.ExternalField.BandCost
public import UniqueCFT.Lattice.ExternalField.Disagreement
import IsingI.WireBound.Absorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-surface estimate for the cost of a band

Changing a patch of radius `s` on the intermediate surface costs at
most a constant times the square root of the density ratio. The constant
does not depend on the field or on the number of spins in the patch.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open IsingI.BoxHit (density density_pos)

/-- A coupling does not depend on the choice of a finite enumeration. -/
theorem TableCoupling.change_fintype {A : Type*} {F F' : Fintype A} {p q : A → ℝ} {π : A → A → ℝ}
    (h : @TableCoupling A F p q π) : @TableCoupling A F' p q π := by
  rw [Subsingleton.elim F' F]
  exact h

/-- Two laws of the spins on the middle surface, conditioned on the
inner surface being respectively all minus and all plus. -/
def SurfaceCoupling {D : Finset Site} (o : Site) (r t : ℕ) (g : ↥D → ℝ)
    (π : (↥(surface D o t) → Bool) → (↥(surface D o t) → Bool) → ℝ) : Prop :=
  TableCoupling
    (condBlock (coupling (graph D)) g (surface D o r) (surface D o t) ⊥)
    (condBlock (coupling (graph D)) g (surface D o r) (surface D o t) ⊤) π

/-- The distance to the outer surface dominates the patch size, and
the outer radius is at most a fixed multiple of that distance. -/
theorem exists_bandCost_le_disagreement (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
    ∀ {ι : Type*} (D : Finset Site) (o : Site) (g : ↥D → ℝ) (r t R s : ℕ),
      r < t → 0 < s → b * s ≤ R - t → R ≤ k * (R - t) →
    ∀ (I : Finset ι) (P : ι → Finset ↥D),
      (∀ i ∈ I, P i ⊆ surface D o t) → (∀ x ∈ surface D o t, ∃ i ∈ I, x ∈ P i) →
      (∀ i ∈ I, ∃ p : Site, latticeRadius (p - o) ≤ t ∧ ∀ x ∈ P i, latticeRadius (x.val - p) ≤ s) →
    ∀ π, SurfaceCoupling o r t g π →
      bandCost D o r R g ≤ C * Real.sqrt (density ν R / density ν s) *
        ∑ i ∈ I, patchDisagreement π (P i) := by
  obtain ⟨a, A, ha, hA, hglobal⟩ := exists_separated_crossRatio ν k hk
  obtain ⟨c, B, _, hB, hlocal⟩ := exists_exterior_crossRatio ν
  have hA' : 0 < A := zero_lt_one.trans_le hA
  refine ⟨max a c, 2 * A * (B * (k : ℝ) ^ 2), ha.trans (le_max_left _ _), by positivity, ?_⟩
  intro ι D o g r t R s hr hs hwidth haspect I P hP hcov hcenter π hπ
  have h₁ := (Nat.mul_le_mul_right s (le_max_left a c)).trans hwidth
  have h₂ := (Nat.mul_le_mul_right s (le_max_right a c)).trans hwidth
  have h₃ := (Nat.le_mul_of_pos_right a hs).trans h₁
  have ht : t < R := by omega
  let J := coupling (graph D)
  let S := surface D o r
  let U := surface D o t
  let T := surface D o R
  have hsep : Separates J S U T :=
    separates_inside ((surface_subset_inside D o r).trans (inside_mono D o r hr.le))
      (fun _ hi => ht.trans_eq (mem_surface.mp hi).symm)
  have hC : CrossRatioBound (blockWeight J g U T) A := by
    refine hglobal D o (R - t) h₃ U T ?_ ?_ g
    · exact fun _ hx => (mem_surface.mp hx).trans_le (ht.le.trans haspect)
    · intro x hx y hy
      have hxy := radius_triangle y.val x.val o
      rw [mem_surface.mp hx, mem_surface.mp hy] at hxy
      omega
  let d := B * (k : ℝ) ^ 2 * Real.sqrt (density ν R / density ν s)
  have hd : 0 ≤ d := by unfold d; positivity
  have hcost : B * Real.sqrt (density ν (R - t) / density ν s) ≤ d := by
    have h₄ : 0 < R - t := by omega
    have h₅ := IsingI.WireBound.root_density_le ν h₄ (Nat.sub_le R t) haspect
    unfold d
    rw [Real.sqrt_div (density_pos ν h₄).le, Real.sqrt_div (density_pos ν (by omega : 0 < R)).le]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₅
      (Real.sqrt_nonneg (density ν s))) hB.le).trans_eq ?_
    ring
  have hp : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + d) := by
    intro i hi f
    obtain ⟨p, hpo, hpi⟩ := hcenter i hi
    have hT : ∀ y ∈ T, R - t ≤ latticeRadius (y.val - p) := by
      intro y hy
      have hdist := radius_triangle y.val p o
      rw [mem_surface.mp hy] at hdist
      omega
    exact (hlocal D p s (R - t) hs h₂ _ _ hpi hT f).mono
      (blockWeight_nonneg _ _ _ _) (add_le_add_right hcost _)
  unfold SurfaceCoupling at hπ
  have hb := extremeLogOdds_le_disagreement (π := π) (d := fun _ => d) hsep
    (surface_disjoint D o (hr.trans ht)) (surface_disjoint D o ht)
    hP hcov (fun _ _ => hd) hC hp (TableCoupling.change_fintype hπ)
  rw [← Finset.mul_sum, ← mul_assoc] at hb
  simpa only [bandCost, J, S, T, d, mul_assoc] using hb

end UniqueCFT.Mixing
end
