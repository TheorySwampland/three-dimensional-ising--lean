module

public import UniqueCFT.Lattice.Collision.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selecting complete, silent integer boxes inside the physical hole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision IsingI.Harnack

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B]
    {D : Finset Site} {a : ↥D → B} {r : X → Site} {v : X → ℝ} {g : Geometry}
    {b N t : ℕ} {P L R w u d gap : ℝ} {x y : X} {o : Site}

theorem level_le {s : Regime} (h : s.Level N w) : w ≤ s.l := by
  rcases h with rfl | ⟨i, rfl⟩
  · exact le_rfl
  · exact (s.width_antitone (Nat.zero_le _)).trans_eq s.width_zero

theorem width_le (s : Regime) (i : ℕ) : s.width i ≤ s.l :=
  (s.width_antitone (Nat.zero_le _)).trans_eq s.width_zero

theorem radius_real_triangle (i j k : Site) :
    (latticeRadius (i - k) : ℝ) ≤ (latticeRadius (i - j) : ℝ) + latticeRadius (j - k) := by
  exact_mod_cast radius_triangle i j k

theorem midpoint_le {i j o : Site} (h : i + j = 2 • o) :
    latticeRadius (i - o) ≤ latticeRadius (j - i) := by
  refine Finset.sup_le fun c _ => ?_
  have hc := congrFun h c
  have hd := coord_bound (j - i) c
  simp only [Pi.sub_apply, Pi.add_apply, two_smul] at hc hd ⊢
  omega

namespace Mesh

variable (h : Mesh a r v g b N R P L)
include h

theorem full_of_radius (hx : v x ≠ 0)
    (hsize : (latticeRadius (o - r x) : ℝ) + t ≤ 2 * (g.s.l * R) / P) :
    translate o (box t) ⊆ D := by
  intro i hi
  refine h.buffer.full x hx i ((radius_real_triangle i o (r x)).trans ?_)
  rw [add_comm]
  exact (add_le_add le_rfl (Nat.cast_le.mpr (mem_cube.mp hi))).trans hsize

theorem silent_of_radius (hx : v x ≠ 0)
    (hsize : (latticeRadius (o - r x) : ℝ) + t ≤ 2 * (g.s.l * R) / P) :
    Silent a o t := by
  intro i hi
  refine h.buffer.silent x hx i ((radius_real_triangle i.val o (r x)).trans ?_)
  rw [add_comm]
  exact (add_le_add le_rfl (Nat.cast_le.mpr hi.le)).trans hsize

/-- The same factor-of-two slack accounts for both the shift of the
lattice center and the radius of the silent box. -/
theorem free (hx : v x ≠ 0) (hu : u ≤ g.s.l) (hz : 8 * P ≤ u * R)
    (hgap : u / 4 ≤ gap) (ho : (latticeRadius (o - r x) : ℝ) ≤ u * R / P)
    (ht : Depth P (u * R) t) : FreeBox a r x gap o t := by
  have hp := h.ratios.pad_pos
  have hpad := h.ratios.padding
  have hu₀ : 0 ≤ u * R := by linarith
  have ht' : (t : ℝ) ≤ u * R / P := by rw [le_div_iff₀ hp, mul_comm]; exact ht.upper
  have hsum : (latticeRadius (o - r x) : ℝ) + t ≤ 2 * (u * R) / P := by
    rw [mul_div_assoc, two_mul]
    exact add_le_add ho ht'
  have hsize := hsum.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu h.pos.le) (by norm_num)) hp.le)
  refine ⟨h.full_of_radius hx hsize, h.silent_of_radius hx hsize, ?_⟩
  intro y hy
  have h₁ := (h.sampling.lower x y).trans (radius_real_triangle (r y) o (r x))
  have h₂ := mul_le_mul_of_nonneg_left (hgap.trans hy) h.pos.le
  have h₃ : 2 * (u * R) / P ≤ 2 * (u * R) / 32 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hpad
  have he : (t : ℝ) ≤ latticeRadius (r y - o) := by
    linarith only [h₁, h₂, hsum, h₃, hpad, hz]
  exact_mod_cast he

theorem free_center (hx : v x ≠ 0) (hu : u ≤ g.s.l) (hz : 8 * P ≤ u * R)
    (hgap : u / 4 ≤ gap) (ht : Depth P (u * R) t) : FreeBox a r x gap (r x) t := by
  apply h.free hx hu hz hgap _ ht
  have he : latticeRadius (r x - r x) = 0 := by simp [latticeRadius]
  rw [he, Nat.cast_zero]
  exact div_nonneg (by linarith [h.ratios.pad_pos]) h.ratios.pad_pos.le

/-- In a dyadic bin the mesh errors are smaller than the bin width. -/
theorem bin_distance {i : Fin N} (hi : g.s.bin i (dist x y)) :
    g.s.width i * R ≤ 3 * (latticeRadius (r y - r x) : ℝ) ∧
    4 * (latticeRadius (r y - r x) : ℝ) ≤ 5 * (g.s.width i * R) := by
  have h₁ := h.sampling.lower x y
  have h₂ := h.sampling.upper x y
  have h₃ := h.ratios.large.trans (h.fine_at_bin i)
  have hl := mul_lt_mul_of_pos_right hi.1 h.pos
  have hu := mul_le_mul_of_nonneg_right hi.2 h.pos.le
  constructor <;> linarith

theorem small_depth {i : Fin N} (hsmall : Depth 32 (g.s.width i * R) t) :
    Fits L R (g.s.width i) t :=
  hsmall.fits (by norm_num) (zero_le_one.trans h.ratios.one_le) h.pos
    ((width_le g.s _).trans g.s.small) (g.s.width_pos _)
    (mul_le_mul_of_nonneg_right (by linarith [h.ratios.large]) (g.s.width_pos _).le)

theorem small_radius (i : Fin N) : ∃ t, Depth 32 (g.s.width i * R) t :=
  depth_exists (by norm_num) (by linarith [h.ratios.large, h.fine_at_bin i])

theorem far_radius {u : ℝ} (hu : g.s.Level N u) : ∃ T, Depth P (u * R) T :=
  depth_exists h.ratios.pad_pos (by linarith [h.ratios.pad, h.ratios.pad_pos, h.fine_at hu])

theorem far_depth (hu : g.s.Level N u) (ht : Depth P (u * R) t) : Fits L R u t :=
  ht.fits (by linarith [h.ratios.padding]) (zero_le_one.trans h.ratios.one_le)
    h.pos ((level_le hu).trans g.s.small) hu.pos
    (mul_le_mul_of_nonneg_right (by linarith [h.ratios.pad, h.ratios.pad_pos]) hu.pos.le)

end Mesh
end UniqueCFT.Lattice.Collision
end
