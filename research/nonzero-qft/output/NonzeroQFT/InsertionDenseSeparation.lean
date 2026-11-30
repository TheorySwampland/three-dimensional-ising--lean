module

public import NonzeroQFT.ContactSeparation
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Compact subsets of separated positive-time configurations. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter OsterwalderSchraderAxiom Set
open scoped Topology

/-- A common positive lower bound for a finite family of positive numbers. -/
theorem exists_pos_le_finite {ι : Type*} [Finite ι] {R : ι → ℝ}
    (hR : ∀ i, 0 < R i) : ∃ r > (0 : ℝ), ∀ i, r ≤ R i := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r ≤ R i := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).eventually_le_const (hR i)).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact (hpos.and h).exists

/-- Every distinct tuple has a positive common separation radius. -/
theorem exists_pos_mem_separationClosed {k : ℕ} {x : Config 2 k}
    (hx : Function.Injective x) : ∃ r > (0 : ℝ), x ∈ separationClosed k r := by
  classical
  let R (p : Fin k × Fin k) : ℝ := if p.1 = p.2 then 1 else ‖x p.1 - x p.2‖
  have hR (p : Fin k × Fin k) : 0 < R p := by
    by_cases h : p.1 = p.2
    · simp [R, h]
    · simpa [R, h] using (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => h (hx heq)))
  obtain ⟨r, hr, h⟩ := exists_pos_le_finite hR
  exact ⟨r, hr, fun i j hij => by simpa only [R, ite_eq_right hij] using h (i, j)⟩

/-- Perturbing all coordinates by at most `r` diminishes pairwise separation by
at most `2*r`. -/
theorem mem_separationClosed_of_dist {k : ℕ} {x y : Config 2 k} {a b r : ℝ}
    (hx : x ∈ separationClosed k a) (hab : b + 2 * r ≤ a)
    (hr : ∀ i, dist (x i) (y i) ≤ r) : y ∈ separationClosed k b := by
  intro i j hij
  have hp : a ≤ dist (x i) (x j) := by simpa only [dist_eq_norm] using hx i j hij
  have hdist := dist_triangle4 (x i) (y i) (y j) (x j)
  rw [dist_comm (y j) (x j)] at hdist
  rw [← dist_eq_norm]
  linarith [hr i, hr j]

/-- A positive separation bound implies a tuple is injective. -/
theorem injective_of_mem_separationClosed {k : ℕ} {a : ℝ} (ha : 0 < a)
    {x : Config 2 k} (hx : x ∈ separationClosed k a) : Function.Injective x := by
  intro i j heq
  by_contra hij
  have h := hx i j hij
  rw [heq, sub_self, norm_zero] at h
  exact ha.not_ge h

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
