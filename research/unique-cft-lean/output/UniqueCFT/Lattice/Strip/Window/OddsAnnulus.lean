module

public import UniqueCFT.Lattice.Strip.Window.OddsSquare
public import UniqueCFT.Lattice.Strip.Window.OddsRadial
import Mathlib.Tactic.Linarith

/-! Canonical inner and outer records for one square piece. The edge
curve and the physical center are fixed while the band width shrinks.
The four endpoint predicates can refer to the exact retained records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

/-- Inside the retreat of the separator. -/
def squareInner (a : ℕ → ℝ) (l : ℝ) (i : PlaneSite) (δ : ℝ)
    (E : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  (E n).filter (fun j => squareDist (a n) l i j ≤ 3 * l / 2 - δ)

/-- The exterior does not move when the strip gets narrower. -/
def squareOuter (a : ℕ → ℝ) (l : ℝ) (i : PlaneSite)
    (E : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  (E n).filter (fun j => 3 * l / 2 ≤ squareDist (a n) l i j)

/-- The only records removed from the comparison. -/
def squareStrip (a : ℕ → ℝ) (l : ℝ) (i : PlaneSite) (δ : ℝ)
    (E : ℕ → Finset PlaneSite) (n : ℕ) : Finset PlaneSite :=
  (E n).filter (fun j =>
    3 * l / 2 - δ < squareDist (a n) l i j ∧ squareDist (a n) l i j < 3 * l / 2)

/-- Exactly four records are required to converge at each strip width. -/
def SquareTests (a : ℕ → ℝ) (l : ℝ) (i : PlaneSite) (S E F : ℕ → Finset PlaneSite)
    (P : (ℕ → Finset PlaneSite) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ l / 8 →
    P (fun n => S n ∪ squareInner a l i δ E n) ∧ P (squareInner a l i δ E) ∧
    P (squareOuter a l i E) ∧ P (fun n => squareOuter a l i E n ∪ F n)

variable {a : ℕ → ℝ} {l δ : ℝ} {i : PlaneSite} {S E F : ℕ → Finset PlaneSite}
    {P : (ℕ → Finset PlaneSite) → Prop}

theorem radialGap_square (hl : 0 < l) (hδ : 0 < δ) (hd : δ ≤ l / 8)
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, squareDist (a n) l i j ≤ l / 2)
    (hf : ∀ᶠ n in atTop, ∀ k ∈ F n, 3 * l / 2 ≤ squareDist (a n) l i k)
    (E : ℕ → Finset PlaneSite) :
    Nonempty (UniqueCFT.Transfer.RadialGap a
      (lifted (fun n => S n ∪ squareInner a l i δ E n))
      (lifted (fun n => squareOuter a l i E n ∪ F n))) := by
  refine ⟨⟨Germ.lift (Germ.center l i), 3 * l / 2 - δ, 3 * l / 2,
    by linarith, by linarith, ?_, ?_⟩⟩
  · filter_upwards [hs] with n hn
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    change squareDist (a n) l i j ≤ _
    rcases Finset.mem_union.mp hj with hj | hj
    · linarith only [hn j hj, hd, hl]
    · exact (Finset.mem_filter.mp hj).2
  · filter_upwards [hf] with n hn
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (Finset.mem_filter.mp hj).2
    · exact hn j hj

theorem radialCuts_square (hp : ∀ᶠ n in atTop, 0 < a n) (hl : 0 < l)
    (hs : ∀ᶠ n in atTop, ∀ j ∈ S n, squareDist (a n) l i j ≤ l / 2)
    (hf : ∀ᶠ n in atTop, ∀ k ∈ F n, 3 * l / 2 ≤ squareDist (a n) l i k)
    (ht : SquareTests a l i S E F P) :
    RadialCuts a (fun _ => (1, 0)) S E F P := by
  obtain ⟨γ, u, v, hγ, htube⟩ := (Germ.edges_cover (Germ.center l i)
    (show 0 < 3 * l by linarith)).tubes
  refine ⟨l / 8, γ, u, v, by linarith, hγ, ?_⟩
  intro δ hδ hd
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht δ hδ hd
  refine ⟨squareInner a l i δ E, squareOuter a l i E, squareStrip a l i δ E,
    radialGap_square hl hδ hd hs hf E, h₁, h₂, h₃, h₄, ?_⟩
  filter_upwards [hp, hs] with n hn hs'
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [squareInner, squareOuter, squareStrip, Finset.mem_union, Finset.mem_filter]
    grind
  · intro j hj
    obtain ⟨_, hj₁, hj₂⟩ := Finset.mem_filter.mp hj
    change 3 * l / 2 - δ < squareDist (a n) l i j at hj₁
    change squareDist (a n) l i j < 3 * l / 2 at hj₂
    rw [squareDist_eq] at hj₁ hj₂
    exact htube _ _ (Germ.retreat_edge (by linarith) hj₂.le hj₁)
  · intro j hj k hk
    have hu : 3 * l / 2 - δ < squareDist (a n) l i j := (Finset.mem_filter.mp hj).2.1
    linarith only [squareDist_triangle hn l i j k, hs' k hk, hu, hd, hl]

end UniqueCFT.StripWindow.Likelihood
end
