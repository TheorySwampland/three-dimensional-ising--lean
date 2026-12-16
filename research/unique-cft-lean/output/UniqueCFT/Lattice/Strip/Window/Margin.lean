module

public import UniqueCFT.Lattice.Strip.Window.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Physical clearance for test recovery and exterior localization.

A strict geometric margin gives a positive Euclidean radius independent
of the scale, the grid angle and the chosen point of the lattice cell.
The physical position of a lattice site uses the undisplaced lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep

namespace Panels

variable {p q : Panels} {s : ℝ}

theorem Inside.clearance (h : p.Inside q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z w : ℂ, dist z w ≤ δ →
      (z ∈ p.first 1 → w ∈ q.first 1) ∧ (z ∈ p.second 1 → w ∈ q.second 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  let δ := min (p.x - q.x) (min (q.x + q.length - (p.x + p.length))
    (min (p.y - p.depth - (q.y - q.depth)) (min (q.y - p.y)
      (min (p.y + p.gap - (q.y + q.gap))
        (q.y + q.gap + q.depth - (p.y + p.gap + p.depth))))))
  have hd : 0 < δ := by
    simp only [δ, lt_min_iff, sub_pos]
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  refine ⟨δ, hd, fun z w hz => ?_⟩
  have hh : dist z w ≤ δ := hz
  simp only [δ, le_min_iff] at hh
  obtain ⟨a, b, c, d, e, f⟩ := hh
  have hx : |z.re - w.re| ≤ dist z w := by
    rw [dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hy : |z.im - w.im| ≤ dist z w := by
    rw [dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  simp only [first, second, Set.mem_ofPred_eq, one_mul]
  constructor <;> rintro ⟨i, j, k, l⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem first_scale (hs : 0 < s) (z : ℂ) :
    z ∈ p.first s ↔ s⁻¹ • z ∈ p.first 1 := by
  simp only [first, Set.mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    one_mul, lt_inv_mul_iff₀ hs, inv_mul_lt_iff₀ hs]

theorem second_scale (hs : 0 < s) (z : ℂ) :
    z ∈ p.second s ↔ s⁻¹ • z ∈ p.second 1 := by
  simp only [second, Set.mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    one_mul, lt_inv_mul_iff₀ hs, inv_mul_lt_iff₀ hs]

theorem displacement {ω : Circle × ℂ} (hω : ω.2 ∈ cell) (hs : 0 < s) (i : Sweep.Site) :
    dist (s⁻¹ • position ω i) (rotation ω.1 (s⁻¹ • embed i)) ≤ 2 / s := by
  rw [position, ← map_smul, LinearIsometryEquiv.dist_map, dist_eq_norm, ← smul_sub,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_two_of_mem_cell hω) (inv_nonneg.mpr hs.le)

/-- In both directions, points up to a fixed distance from a smaller
window are eventually included in the larger window. -/
theorem Inside.sample_clearance (h : p.Inside q) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ (i : Sweep.Site) (z : ℂ), dist ((N n)⁻¹ • embed i) z ≤ δ →
        (i ∈ (p.sample ω (N n)).first → z ∈ q.left ω.1) ∧
        (i ∈ (p.sample ω (N n)).second → z ∈ q.right ω.1) ∧
        (z ∈ p.left ω.1 → i ∈ (q.sample ω (N n)).first) ∧
        (z ∈ p.right ω.1 → i ∈ (q.sample ω (N n)).second) := by
  obtain ⟨δ, hd, hh⟩ := h.clearance
  refine ⟨δ / 2, half_pos hd, ?_⟩
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN
  filter_upwards [hN.eventually (eventually_gt_atTop 0), ht.eventually_lt_const (half_pos hd)]
    with n hn hd'
  intro ω hω i z hz
  have hs : dist ((N n)⁻¹ • position ω i) (rotation ω.1 z) ≤ δ := by
    refine (dist_triangle _ (rotation ω.1 ((N n)⁻¹ • embed i)) _).trans ?_
    rw [LinearIsometryEquiv.dist_map]
    exact (add_le_add ((displacement hω hn i).trans hd'.le) hz).trans_eq (add_halves _)
  have hs' := hs
  rw [dist_comm] at hs'
  simp only [sample, left, right, Set.mem_preimage, mem_sites (first_window _ _).bounded,
    mem_sites (second_window _ _).bounded, first_scale hn, second_scale hn]
  exact ⟨(hh _ _ hs).1, (hh _ _ hs).2, (hh _ _ hs').1, (hh _ _ hs').2⟩

end Panels

end UniqueCFT.StripWindow
end
