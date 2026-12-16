module

public import UniqueCFT.Lattice.Narrow.Separation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-! A separating set can have finitely many components. A single curve
controls its covering number, while the distance to the far endpoint
is always measured from the original set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Entropy Set

/-- A set covered by a finite-length parametrized curve. The curve may
contain extra connecting segments, which are irrelevant for separation. -/
def CurveCover (A : Set ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (u v : ℝ), u ≤ v ∧ BoundedVariationOn γ (Icc u v) ∧ A ⊆ γ '' Icc u v

variable {A B : Set ℂ} {a δ D u v : ℝ} {ω : Circle × ℂ} {i j : PlaneSite}

theorem CurveCover.mono (h : CurveCover B) (hAB : A ⊆ B) : CurveCover A := by
  obtain ⟨γ, u, v, huv, hγ, hs⟩ := h
  exact ⟨γ, u, v, huv, hγ, hAB.trans hs⟩

/-- One curve covers all sufficiently thin tubes with the same length. -/
theorem CurveCover.tubes (h : CurveCover A) :
    ∃ (γ : ℝ → ℂ) (u v : ℝ), BoundedVariationOn γ (Icc u v) ∧
      ∀ δ x, x ∈ Metric.thickening δ A → InTube γ u v δ x := by
  obtain ⟨γ, u, v, _, hγ, hs⟩ := h
  refine ⟨γ, u, v, hγ, ?_⟩
  intro δ x hx
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨t, ht, rfl⟩ := hs hz
  exact ⟨t, ht, hd.le⟩

/-- The auxiliary connecting segments need not avoid the distant region. -/
theorem tube_separation_of_set (ha : 0 < a) (hδ : δ ≤ D / 2)
    (hi : a • Sweep.position ω i ∈ Metric.thickening δ A)
    (hj : ∀ z ∈ A, D ≤ dist (a • Sweep.position ω j) z) :
    D / 4 ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hi
  have hr := (hj z hz).trans (dist_triangle _ (a • Sweep.position ω i) _)
  linarith only [hr, hd, hδ, distance_le_radius ha ω j i]

theorem boundedVariationOn_smooth {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc u v)) :
    BoundedVariationOn γ (Icc u v) := by
  obtain ⟨_, h⟩ := hγ.exists_lipschitzOnWith one_ne_zero (convex_Icc u v) isCompact_Icc
  exact h.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc u v)

theorem CurveCover.smooth {γ : ℝ → ℂ} (huv : u ≤ v) (hγ : ContDiffOn ℝ 1 γ (Icc u v)) :
    CurveCover (γ '' Icc u v) :=
  ⟨γ, u, v, huv, boundedVariationOn_smooth hγ, Subset.rfl⟩

theorem CurveCover.piecewise {γ : ℝ → ℂ} {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ)
    (hγ : ∀ i < n, ContDiffOn ℝ 1 γ (Icc (t i) (t (i + 1)))) :
    CurveCover (γ '' Icc (t 0) (t n)) := by
  refine ⟨γ, t 0, t n, ht (Nat.zero_le _), ?_, Subset.rfl⟩
  unfold BoundedVariationOn
  rw [← eVariationOn.sum' γ ht]
  exact ENNReal.sum_ne_top.mpr fun i hi =>
    boundedVariationOn_smooth (hγ i (Finset.mem_range.mp hi))

theorem CurveCover.empty : CurveCover ∅ :=
  (CurveCover.smooth (γ := fun _ => 0) (u := 0) (v := 1) zero_le_one
    contDiffOn_const).mono (empty_subset _)

end UniqueCFT.Narrow
end
