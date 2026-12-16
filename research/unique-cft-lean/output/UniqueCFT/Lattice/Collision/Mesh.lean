module

public import UniqueCFT.Lattice.Collision.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric parameters on a finite grid

The sampler is defined on all positions. The complete, unobserved cube
is required only at positions with nonzero velocity. Its size is a fixed
proportion of the outer physical width.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision

variable {X B : Type*} [PseudoMetricSpace X]

/-- Distance comparison and integral midpoints on the even sublattice. -/
structure Sampling (r : X → Site) (R : ℝ) : Prop where
  lower : ∀ x y, R * dist x y - 2 ≤ (latticeRadius (r y - r x) : ℝ)
  upper : ∀ x y, (latticeRadius (r y - r x) : ℝ) ≤ R * dist x y + 2
  midpoint : ∀ x y, ∃ o : Site, r x + r y = 2 • o

/-- Fixed constants for all integer rounding and geometry comparisons. -/
structure Ratios (b : ℕ) (A P L : ℝ) : Prop where
  positive : 2 ≤ b
  padding : 32 ≤ P
  separation : 128 * b * P ≤ A
  dilation : 4096 * P * A * (A + 1) ≤ L

/-- A complete field-free buffer around every moving position. -/
structure Buffer {D : Finset Site} [NormedAddCommGroup B] (a : ↥D → B)
    (r : X → Site) (v : X → ℝ) (l R P : ℝ) : Prop where
  full : ∀ x, v x ≠ 0 → ∀ i, (latticeRadius (i - r x) : ℝ) ≤ 2 * (l * R) / P → i ∈ D
  silent : ∀ x, v x ≠ 0 → ∀ i : ↥D, (latticeRadius (i.val - r x) : ℝ) ≤ 2 * (l * R) / P →
    a i = 0

/-- Fine mesh after a finite dyadic cutoff has been fixed. -/
structure Mesh {D : Finset Site} [NormedAddCommGroup B] (a : ↥D → B)
    (r : X → Site) (v : X → ℝ) (g : Geometry) (b N : ℕ) (R P L : ℝ) : Prop where
  ratios : Ratios b g.A P L
  sampling : Sampling r R
  buffer : Buffer a r v g.s.l R P
  fine : L ≤ g.s.width N * R

variable {b N : ℕ} {A P L R w : ℝ}

namespace Ratios

variable (h : Ratios b A P L)
include h

theorem b_pos : 0 < (b : ℝ) :=
  Nat.cast_pos.mpr (by have := h.positive; omega)

theorem pad_pos : 0 < P := by linarith [h.padding]

theorem sep : 128 * P ≤ A := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := h.positive; omega)
  exact (show 128 * P ≤ 128 * b * P by
    have := h.pad_pos
    nlinarith).trans h.separation

theorem sep_large : 4 ≤ A := by linarith [h.sep, h.padding]

theorem sep_pos : 0 < A := by linarith [h.sep_large]

theorem scale : 4096 * P * A ≤ L :=
  (le_mul_of_one_le_right (by have := h.pad_pos; have := h.sep_pos; positivity)
    (show 1 ≤ A + 1 by linarith [h.sep_pos])).trans h.dilation

theorem pad : 4096 * P ≤ L :=
  (le_mul_of_one_le_right (by linarith [h.pad_pos])
    (show 1 ≤ A by linarith [h.sep_large])).trans h.scale

theorem large : 4096 ≤ L := by linarith [h.pad, h.padding]

theorem one_le : 1 ≤ L := by linarith [h.large]

theorem span : 1024 * (A + 1) ≤ L := by
  have h₀ : 4096 * A ≤ 4096 * P * A :=
    mul_le_mul_of_nonneg_right (by linarith [h.padding]) h.sep_pos.le
  linarith [h.scale, h.sep_large]

end Ratios

variable [NormedAddCommGroup B] {D : Finset Site} {a : ↥D → B}
    {r : X → Site} {v : X → ℝ} {g : Geometry}

namespace Mesh

variable (h : Mesh a r v g b N R P L)
include h

theorem pos : 0 < R :=
  pos_of_mul_pos_right ((zero_lt_one.trans_le h.ratios.one_le).trans_le h.fine)
    (g.s.width_pos N).le

theorem fine_at (hw : g.s.Level N w) : L ≤ w * R := by
  apply h.fine.trans
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rcases hw with rfl | ⟨i, rfl⟩
  · exact (g.s.width_antitone (Nat.zero_le _)).trans_eq g.s.width_zero
  · exact g.s.width_antitone i.isLt.le

theorem fine_at_bin (i : Fin N) : L ≤ g.s.width i * R :=
  h.fine_at (Or.inr ⟨i, rfl⟩)

end Mesh

end UniqueCFT.Lattice.Collision
end
