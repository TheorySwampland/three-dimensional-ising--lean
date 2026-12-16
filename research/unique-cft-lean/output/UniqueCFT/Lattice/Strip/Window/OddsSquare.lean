module

public import UniqueCFT.Lattice.Strip.Window.OddsCube
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith

/-! A strip on the inside of a fixed square cuts an arbitrary conditioning
record. The near record lies in the concentric square of one third the
side length. This permits the same separation constant for every strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {a : ℕ → ℝ} {l : ℝ} {S E F : ℕ → Finset PlaneSite}

theorem squareDist_triangle {s : ℝ} (hs : 0 < s) (l : ℝ) (i j k : PlaneSite) :
    squareDist s l i j ≤ s * latticeRadius (planeEmbed k - planeEmbed j) + squareDist s l i k := by
  rw [← Observation.site_distance hs, dist_comm (latticePoint s (planeEmbed k))
    (latticePoint s (planeEmbed j))]
  exact dist_triangle _ _ _

theorem distance_le_squareDist {s : ℝ} (hs : 0 < s) (l : ℝ) (i j k : PlaneSite) :
    s * latticeRadius (planeEmbed j - planeEmbed k) ≤ squareDist s l i j + squareDist s l i k := by
  rw [← Observation.site_distance hs]
  exact dist_triangle_right _ _ _

/-- Uniform in the shape, size and overlaps of the conditioning record.
The neutral frame is used for the geometric witnesses only. -/
theorem geometricCuts_square (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < a n) (hl : 0 < l) (i : PlaneSite)
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, squareDist (a n) l i j ≤ l / 2)
    (hf : ∀ᶠ n in atTop, ∀ j ∈ S n, ∀ k ∈ F n,
      3 * l ≤ a n * (latticeRadius (planeEmbed k - planeEmbed j) : ℝ))
    (E : ℕ → Finset PlaneSite) :
    GeometricCuts a (fun _ => (1, 0)) S E F := by
  obtain ⟨γ, u, v, hγ, ht⟩ := (Germ.edges_cover (Germ.center l i)
    (show 0 < 3 * l by linarith)).tubes
  refine ⟨l / 8, γ, u, v, by linarith, hγ, ?_⟩
  intro δ hδ hd
  let L (n : ℕ) := if (S n).Nonempty then
    (E n).filter (fun j => squareDist (a n) l i j ≤ 3 * l / 2 - δ) else ∅
  let R (n : ℕ) := if (S n).Nonempty then
    (E n).filter (fun j => 3 * l / 2 ≤ squareDist (a n) l i j) else E n
  let B (n : ℕ) := if (S n).Nonempty then (E n).filter (fun j =>
    3 * l / 2 - δ < squareDist (a n) l i j ∧ squareDist (a n) l i j < 3 * l / 2) else ∅
  refine ⟨L, R, B, cubic_of_square (l := l) ha hp i hδ (by linarith) ?_, ?_⟩
  · filter_upwards [hp, hs, hf] with n hn hs' hf'
    intro h
    have he : (S n).Nonempty := by
      by_contra hh
      have he : L n = ∅ := by simp only [L, ite_eq_right hh]
      rw [he, Finset.union_empty] at h
      exact hh h
    obtain ⟨j, hj⟩ := he
    have he : (S n).Nonempty := ⟨j, hj⟩
    constructor
    · intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · linarith only [hs' _ hk, hd, hl]
      · simp only [L, ite_eq_left he, Finset.mem_filter] at hk
        exact hk.2
    · intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · simp only [R, ite_eq_left he, Finset.mem_filter] at hk
        exact hk.2
      · linarith only [hf' j hj k hk, distance_le_squareDist hn l i k j, hs' j hj, hl]
  · filter_upwards [hp, hs] with n hn hs'
    by_cases he : (S n).Nonempty
    · simp only [L, R, B, ite_eq_left he]
      refine ⟨?_, ?_, ?_⟩
      · ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        grind
      · intro j hj
        obtain ⟨_, hj₁, hj₂⟩ := Finset.mem_filter.mp hj
        rw [squareDist_eq] at hj₁ hj₂
        exact ht _ _ (Germ.retreat_edge (by linarith) hj₂.le hj₁)
      · intro j hj k hk
        have hu := (Finset.mem_filter.mp hj).2.1
        linarith only [squareDist_triangle hn l i j k, hs' k hk, hu, hd, hl]
    · simp [L, R, B, he]

end UniqueCFT.StripWindow.Likelihood
end
