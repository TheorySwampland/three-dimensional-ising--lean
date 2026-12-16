module

public import UniqueCFT.Lattice.Collision.Isolated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer boxes for the uncentered triple

Failure of pair isolation bounds the larger width by a fixed multiple
of the first one. The two spins without a derivative are projected at
the smaller width. The odd transfer therefore still pays for the full
enclosing scale.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision.Mesh

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision IsingI.Harnack

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B]
    {D : Finset Site} {a : ↥D → B} {r : X → Site} {v : X → ℝ} {g : Geometry}
    {b N t s U : ℕ} {P L R u : ℝ} {y : Fin 3 → X} {d w : Fin N}
    {ν : CriticalState} {e : Site}

private theorem obstructed (hi : ¬g.isolated y 0 1) (hc : g.small (dist (y 0) (y 1)))
    (hd : g.s.bin d (dist (y 0) (y 1))) (hw : g.s.bin w (dist (y 1) (y 2))) :
    g.s.width w ≤ 2 * (g.A + 1) * g.s.width d := by
  obtain ⟨k, hk, hk', h⟩ := g.third_close (by decide) hc hi
  have he : k = 2 := by fin_cases k <;> first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim
  subst k
  linarith [hw.1, mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ g.A + 1 by linarith [g.large])]

private theorem split_radii (h : Mesh a r v g b N R P L)
    (hd : g.s.bin d (dist (y 0) (y 1))) (hw : g.s.bin w (dist (y 1) (y 2)))
    (hj : dist (y 0) (y 1) ≤ dist (y 0) (y 2))
    (ht : Depth 32 (g.s.width d * R) t)
    (hs : Depth 32 (min (g.s.width d) (g.s.width w) * R) s)
    (hU : Enclosing (max (g.s.width d) (g.s.width w) * R) U) :
    t + s ≤ latticeRadius (r (y 1) - r (y 0)) ∧
    t + s ≤ latticeRadius (r (y 2) - r (y 0)) ∧
    2 * s ≤ latticeRadius (r (y 2) - r (y 1)) ∧
    latticeRadius (r (y 1) - r (y 0)) + s ≤ U ∧
    latticeRadius (r (y 2) - r (y 0)) + s ≤ U := by
  have hs₁ := hs.upper.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h.pos.le)
  have hs₂ := hs.upper.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h.pos.le)
  have hu₁ := mul_le_mul_of_nonneg_right (le_max_left (g.s.width d) (g.s.width w)) h.pos.le
  have hu₂ := mul_le_mul_of_nonneg_right (le_max_right (g.s.width d) (g.s.width w)) h.pos.le
  have hz := (h.sampling.lower (y 0) (y 2))
  have hd' := mul_lt_mul_of_pos_right (hd.1.trans_le hj) h.pos
  have hb := h.ratios.large.trans (h.fine_at_bin d)
  obtain ⟨hd₁, hd₂⟩ := h.bin_distance hd
  obtain ⟨hw₁, hw₂⟩ := h.bin_distance hw
  have htri := radius_real_triangle (r (y 2)) (r (y 1)) (r (y 0))
  have hn : 0 ≤ (s : ℝ) := by positivity
  have hm : 0 ≤ (t : ℝ) := by positivity
  have ht' := ht.upper
  have hU' := hU.lower
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (t : ℝ) + s ≤ latticeRadius (r (y 1) - r (y 0)) by linarith)
  · exact_mod_cast (show (t : ℝ) + s ≤ latticeRadius (r (y 2) - r (y 0)) by linarith)
  · exact_mod_cast (show 2 * (s : ℝ) ≤ latticeRadius (r (y 2) - r (y 1)) by linarith)
  · exact_mod_cast (show (latticeRadius (r (y 1) - r (y 0)) : ℝ) + s ≤ U by linarith)
  · exact_mod_cast (show (latticeRadius (r (y 2) - r (y 0)) : ℝ) + s ≤ U by linarith)

variable [InnerProductSpace ℝ B]

theorem crowded (f : Transfer ν) (q : Calibration ν g.s.γ L) (h : Mesh a r v g f.b N R P L)
    (he : latticeRadius e ≤ 2) (hx : v (y 0) ≠ 0) (hi : ¬g.isolated y 0 1)
    (hu : g.s.Level N u) (hd : g.s.bin d (dist (y 0) (y 1)))
    (hw : g.s.bin w (dist (y 1) (y 2))) (hc : g.small (dist (y 0) (y 1)))
    (hj : dist (y 0) (y 1) ≤ dist (y 0) (y 2)) (hfar : g.A * span y 0 1 2 ≤ u) :
    Prediction (Overlap.exteriorPrior a) (signals ν D R r e).ξ (y 0) (u / 2)
      ((signals ν D R r e).triple g y)
      (f.costConstant q * (g.s.width d ^ (-1 : ℝ) * g.s.width w ^ (-2 * g.s.γ) *
        u ^ (-g.s.γ))) := by
  let m := 2 * (g.A + 1)
  have hm : 1 ≤ m := by unfold m; linarith [g.large]
  have hm₀ := zero_le_one.trans hm
  have hwd : g.s.width w ≤ m * g.s.width d := obstructed hi hc hd hw
  have hmax : max (g.s.width d) (g.s.width w) ≤ m * g.s.width d :=
    max_le (le_mul_of_one_le_left (g.s.width_pos _).le hm) hwd
  have hmin : g.s.width w ≤ m * min (g.s.width d) (g.s.width w) := by
    rw [mul_min_of_nonneg _ _ hm₀]
    exact le_min hwd (le_mul_of_one_le_left (g.s.width_pos _).le hm)
  have hs₀ : 8 * 32 ≤ min (g.s.width d) (g.s.width w) * R := by
    rw [min_mul_of_nonneg _ _ h.pos.le]
    exact le_min (by linarith [h.ratios.large, h.fine_at_bin d])
      (by linarith [h.ratios.large, h.fine_at_bin w])
  have hmax₀ : 1 ≤ max (g.s.width d) (g.s.width w) * R :=
    (h.ratios.one_le.trans (h.fine_at_bin d)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h.pos.le)
  obtain ⟨t, ht⟩ := h.small_radius d
  obtain ⟨s, hs⟩ := depth_exists (by norm_num) hs₀
  obtain ⟨U, hU⟩ := enclosing_exists hmax₀
  obtain ⟨hxy, hxz, hyz, hy, hz⟩ := h.split_radii hd hw hj ht hs hU
  obtain ⟨T, hT⟩ := h.far_radius hu
  have h₁ := stretch_bin hd ((mul_le_mul_of_nonneg_left (le_max_left _ _) g.A_pos.le).trans hfar)
  have h₂ := stretch_bin hw ((mul_le_mul_of_nonneg_left (le_max_right _ _) g.A_pos.le).trans hfar)
  have h₃ := hT.transfer h.ratios h.pos (show g.A * max (g.s.width d) (g.s.width w) ≤ 2 * u by
    rw [mul_max_of_nonneg _ _ g.A_pos.le]; exact max_le h₁ h₂) hU.upper
  have hf := h.free_center hx (level_le hu)
    (by linarith [h.ratios.pad, h.ratios.pad_pos, h.fine_at hu])
    (show u / 4 ≤ u / 2 by linarith [hu.pos]) hT
  have hscale : 8 * m * 32 ≤ L := by unfold m; linarith [h.ratios.span, g.large]
  have hs' : Fits L R (g.s.width w) s := by
    apply hs.fits (by norm_num) (zero_le_one.trans h.ratios.one_le) h.pos
      ((min_le_left _ _).trans ((width_le g.s _).trans g.s.small)) (g.s.width_pos w)
    refine (mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 2 * 32)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (le_min (g.s.width_pos _).le (g.s.width_pos _).le)
  have hcompare := compare_enclosing ht hU
    (show max (g.s.width d) (g.s.width w) * R ≤ m * (g.s.width d * R) by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmax h.pos.le) hm₀ hscale
  exact f.raw_signal q hi hf he ht.large hxy hxz hyz hy hz h₃
    (h.small_depth ht) hs' (h.far_depth hu hT) hcompare

end UniqueCFT.Lattice.Collision.Mesh
end
