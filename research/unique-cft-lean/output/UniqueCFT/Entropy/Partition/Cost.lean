module

public import UniqueCFT.Entropy.Partition.Layout
import Mathlib.Tactic.Linarith

/-! Only finitely many squares are used in a fixed observation. The bound
for each one may start at a different volume, even within one frame. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition.Layout

open Finset Filter

variable (p : Layout) {ι : Type*} [DecidableEq ι]

/-- The four finite families of square estimates for this layout. -/
structure Costs (U : Finset ι) (S : Finset ι → Finset ι → ℝ) (pos : ι → ℂ) (C : ℝ) : Prop where
  guard : ∀ t ∈ ({-p.G, p.w} : Finset ℝ), ∀ j ∈ p.joints, SquareAt U S pos C
    (p.seam j - p.G / 2 - p.d) (t - p.d) (p.G + 2 * p.d) p.d
  cut : ∀ t ∈ ({-p.G, p.w} : Finset ℝ), ∀ j ∈ p.joints, SquareAt U S pos C
    (p.seam j - p.G / 2) t p.G p.d
  previous : ∀ i ∈ range p.n, SquareAt U S pos C (p.shifted i) (-p.G) p.L p.G
  far : ∀ i ∈ range p.n, SquareAt U S pos C (p.seam i) (-p.G) p.L (p.L / 2)

variable {C d₀ : ℝ} {pos : ι → ℂ}

theorem costs_of_uniform {U : Finset ι} {S : Finset ι → Finset ι → ℝ}
    (h : SquareBound U S pos C d₀) (hd₀ : d₀ ≤ p.d) : p.Costs U S pos C where
  guard _ _ _ _ := h.squareAt _ _ _ _ (by linarith [p.hG, p.hd]) p.hd hd₀
  cut _ _ _ _ := h.squareAt _ _ _ _ p.hG p.hd hd₀
  previous _ _ := h.squareAt _ _ _ _ p.hL p.hG (hd₀.trans p.hdG)
  far _ _ := h.squareAt _ _ _ _ p.hL (half_pos p.hL) (by linarith [p.hGL, p.hdG, p.hG])

theorem eventually_costs {α : Type*} {l : Filter α} {U : α → Finset ι}
    {S : α → Finset ι → Finset ι → ℝ}
    (h : ∀ x y a d : ℝ, 0 < a → 0 < d → d₀ ≤ d →
      ∀ᶠ n in l, SquareAt (U n) (S n) pos C x y a d)
    (hd₀ : d₀ ≤ p.d) : ∀ᶠ n in l, p.Costs (U n) (S n) pos C := by
  have hguard : ∀ᶠ n in l, ∀ t ∈ ({-p.G, p.w} : Finset ℝ), ∀ j ∈ p.joints,
      SquareAt (U n) (S n) pos C (p.seam j - p.G / 2 - p.d) (t - p.d)
        (p.G + 2 * p.d) p.d :=
    (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr fun _ _ =>
      h _ _ _ _ (by linarith [p.hG, p.hd]) p.hd hd₀
  have hcut : ∀ᶠ n in l, ∀ t ∈ ({-p.G, p.w} : Finset ℝ), ∀ j ∈ p.joints,
      SquareAt (U n) (S n) pos C (p.seam j - p.G / 2) t p.G p.d :=
    (eventually_all_finset _).mpr fun _ _ => (eventually_all_finset _).mpr fun _ _ =>
      h _ _ _ _ p.hG p.hd hd₀
  have hprev : ∀ᶠ n in l, ∀ i ∈ range p.n,
      SquareAt (U n) (S n) pos C (p.shifted i) (-p.G) p.L p.G :=
    (eventually_all_finset _).mpr fun _ _ => h _ _ _ _ p.hL p.hG (hd₀.trans p.hdG)
  have hfar : ∀ᶠ n in l, ∀ i ∈ range p.n,
      SquareAt (U n) (S n) pos C (p.seam i) (-p.G) p.L (p.L / 2) :=
    (eventually_all_finset _).mpr fun _ _ =>
      h _ _ _ _ p.hL (half_pos p.hL) (by linarith [p.hGL, p.hdG, p.hG])
  filter_upwards [hguard, hcut, hprev, hfar] with n hg hc hp hf
  exact ⟨hg, hc, hp, hf⟩

end UniqueCFT.Entropy.Partition.Layout
