module

public import UniqueCFT.Lattice.Collision.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single and pair boxes from the mesh

The reference term uses only a small cube enclosing the pair. For the
centered estimate the outer cube is selected from the available gap.
Its center can be shifted to the lattice midpoint without crossing
either the physical hole or the edge of the unobserved region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision IsingI.Harnack

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B]
    {D : Finset Site} {a : ↥D → B} {r : X → Site} {v : X → ℝ} {g : Geometry}
    {b N t k : ℕ} {P L R w u d : ℝ} {x y : X} {o : Site} {i : Fin N}

theorem stretch_bin (hi : g.s.bin i d) (h : g.A * d ≤ w) :
    g.A * g.s.width i ≤ 2 * w := by
  linarith [mul_lt_mul_of_pos_left hi.1 g.A_pos]

namespace Mesh

variable (h : Mesh a r v g b N R P L)
include h

theorem single_box (hx : v x ≠ 0) (hw : g.s.Level N w) :
    ∃ t, FreeBox a r x (w / (g.A * (g.A + 1))) (r x) t ∧ Fits L R w t ∧ 4 ≤ t := by
  let J := g.A * (g.A + 1)
  have ha := g.A_pos
  have hp := h.ratios.pad_pos
  have hJ : 0 < J := by unfold J; positivity
  have hJ₁ : 1 ≤ J := by unfold J; nlinarith [g.large]
  have hL : 4096 * P * J ≤ L := by unfold J; rw [← mul_assoc]; exact h.ratios.dilation
  have hz : 8 * P ≤ w / J * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ]
    exact (mul_le_mul_of_nonneg_right (by linarith : 8 * P ≤ 4096 * P) hJ.le).trans
      (hL.trans (h.fine_at hw))
  obtain ⟨t, ht⟩ := depth_exists hp hz
  have hw₀ := hw.pos
  have hsmall : w / J ≤ g.s.l := (div_le_self hw₀.le hJ₁).trans (level_le hw)
  refine ⟨t, h.free_center hx hsmall hz (div_le_self (by positivity) (by norm_num)) ht,
    ht.fits (by linarith [h.ratios.padding]) (zero_le_one.trans h.ratios.one_le)
      h.pos (hsmall.trans g.s.small) hw₀ ?_, ht.large⟩
  rw [← mul_div_assoc, le_div_iff₀ hJ, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (by linarith : 2 * P ≤ 4096 * P) hJ.le).trans hL) hw₀.le

theorem inner_box (hi : g.s.bin i (dist x y)) :
    ∃ o t k, PairBox (r x) (r y) o t k ∧ Depth 32 (g.s.width i * R) t ∧
      Enclosing (g.s.width i * R) k := by
  obtain ⟨o, ho⟩ := h.sampling.midpoint x y
  obtain ⟨t, ht⟩ := h.small_radius i
  obtain ⟨k, hk⟩ := enclosing_exists (show 1 ≤ g.s.width i * R from
    h.ratios.one_le.trans (h.fine_at_bin i))
  obtain ⟨hd, hu⟩ := h.bin_distance hi
  have hleft : (latticeRadius (r x - o) : ℝ) ≤ latticeRadius (r y - r x) :=
    Nat.cast_le.mpr (midpoint_le ho)
  have hright : (latticeRadius (r y - o) : ℝ) ≤ latticeRadius (r y - r x) := by
    rw [radius_symm (r y) (r x)]
    exact Nat.cast_le.mpr (midpoint_le ((add_comm (r y) (r x)).trans ho))
  refine ⟨o, t, k, ⟨ho, ht.large, ?_, ?_, ?_⟩, ht, hk⟩
  · exact_mod_cast (show 2 * (t : ℝ) ≤ latticeRadius (r y - r x) by linarith [ht.upper])
  · exact_mod_cast (show (latticeRadius (r x - o) : ℝ) + t ≤ k by
      linarith [ht.upper, hk.lower])
  · exact_mod_cast (show (latticeRadius (r y - o) : ℝ) + t ≤ k by
      linarith [ht.upper, hk.lower])

theorem enclosing_offset (hk : Enclosing (d * R) k) (hd : g.A * d ≤ 2 * w) :
    (k : ℝ) ≤ w * R / P := by
  have hd₀ : 0 ≤ d * R := by linarith [hk.upper, Nat.cast_nonneg (α := ℝ) k]
  rw [le_div_iff₀ h.ratios.pad_pos]
  have h₁ := mul_le_mul_of_nonneg_right h.ratios.sep hd₀
  have h₂ := mul_le_mul_of_nonneg_right hd h.pos.le
  have h₃ := mul_le_mul_of_nonneg_right hk.upper h.ratios.pad_pos.le
  linarith [mul_nonneg h.ratios.pad_pos.le hd₀]

theorem midpoint_offset (hp : PairBox (r x) (r y) o t k) (hk : Enclosing (d * R) k)
    (hd : g.A * d ≤ 2 * w) : (latticeRadius (o - r x) : ℝ) ≤ w * R / P := by
  rw [radius_symm o (r x)]
  exact (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans hp.left)).trans
    (h.enclosing_offset hk hd)

theorem reference_box (hv : v x ≠ v y) (hi : g.s.bin i (dist x y))
    (hd : g.small (dist x y)) (hp : PairBox (r x) (r y) o t k)
    (hk : Enclosing (g.s.width i * R) k) : translate o (box k) ⊆ D := by
  have hw : g.A * g.s.width i ≤ 2 * g.s.l := by
    apply stretch_bin hi
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left dist_nonneg
      (by linarith [g.large])) g.A_pos.le).trans hd.le
  have hsize := h.enclosing_offset hk hw
  by_cases hx : v x = 0
  · have hy : v y ≠ 0 := fun h' => hv (hx.trans h'.symm)
    apply h.full_of_radius hy
    rw [mul_div_assoc, two_mul]
    exact add_le_add (h.midpoint_offset hp.symm hk hw) hsize
  · apply h.full_of_radius hx
    rw [mul_div_assoc, two_mul]
    exact add_le_add (h.midpoint_offset hp hk hw) hsize

theorem outer_pair_box (hx : v x ≠ 0) (hu : g.s.Level N u)
    (hd : g.s.bin i (dist x y)) (ha : g.A * dist x y < u)
    (hp : PairBox (r x) (r y) o t k) (hk : Enclosing (g.s.width i * R) k) :
    ∃ s, FreeBox a r x (g.pairWidth (dist x y) u / 4) o s ∧
      b * k ≤ s ∧ Fits L R u s := by
  let w := g.pairWidth (dist x y) u
  have hwu : w ≤ u := g.pairWidth_le hu.pos ha
  have hlow : u ≤ w * g.A := (div_le_iff₀ g.A_pos).mp (le_max_left _ _)
  have hspan : g.A * g.s.width i ≤ 2 * w := stretch_bin hd (le_max_right _ _)
  have hpa := h.ratios.pad_pos
  have hsize : 8 * P * g.A ≤ L := (mul_le_mul_of_nonneg_right
    (by linarith : 8 * P ≤ 4096 * P) g.A_pos.le).trans h.ratios.scale
  have hz : 8 * P ≤ w * R := by
    apply le_of_mul_le_mul_right _ g.A_pos
    rw [mul_right_comm w]
    exact hsize.trans ((h.fine_at hu).trans (mul_le_mul_of_nonneg_right hlow h.pos.le))
  obtain ⟨s, hs⟩ := depth_exists hpa hz
  refine ⟨s, h.free hx (hwu.trans (level_le hu)) hz le_rfl (h.midpoint_offset hp hk hspan) hs,
    hs.transfer h.ratios h.pos hspan hk.upper, hs.fits (by linarith [h.ratios.padding])
      (zero_le_one.trans h.ratios.one_le) h.pos ((hwu.trans (level_le hu)).trans g.s.small)
      hu.pos ?_⟩
  have hw₀ : 0 < w := pos_of_mul_pos_left (by linarith : 0 < w * R) h.pos.le
  have h₁ := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * P)
  have h₂ := mul_le_mul_of_nonneg_right hsize hw₀.le
  linarith [mul_pos (mul_pos hpa g.A_pos) hw₀]

end Mesh
end UniqueCFT.Lattice.Collision
end
