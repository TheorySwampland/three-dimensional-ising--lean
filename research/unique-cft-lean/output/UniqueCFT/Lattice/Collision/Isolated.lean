module

public import UniqueCFT.Lattice.Collision.Small
import Mathlib.Tactic.Linarith

/-!
# Integer boxes for an isolated pair in a separated triple

Use the midpoint of the first pair as the common center for its
prediction and the final transfer. Its shift from either endpoint is
absorbed by the much larger third-label distance.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Observation.Collision IsingI.Harnack

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B]
    {D : Finset Site} {a : ↥D → B} {r : X → Site} {v : X → ℝ} {g : Geometry}
    {b N t s k U : ℕ} {P L R u : ℝ} {y : Fin 3 → X} {o : Site}
    {d w : Fin N} {ν : CriticalState}

namespace Mesh

private theorem separated_third (h : Mesh a r v g b N R P L)
    (hw : g.s.bin w (dist (y 1) (y 2)))
    (hp : PairBox (r (y 0)) (r (y 1)) o t k) (hks : k ≤ s)
    (hs : Depth P (g.s.width w * R) s) (hU : Enclosing (g.s.width w * R) U) :
    2 * s ≤ latticeRadius (r (y 2) - o) ∧ latticeRadius (r (y 2) - o) + s ≤ U := by
  have hoff : (latticeRadius (r (y 1) - o) : ℝ) ≤ s :=
    Nat.cast_le.mpr (((Nat.le_add_right _ _).trans hp.right).trans hks)
  have h₁ := radius_real_triangle (r (y 2)) o (r (y 1))
  rw [radius_symm o (r (y 1))] at h₁
  have h₂ := radius_real_triangle (r (y 2)) (r (y 1)) o
  obtain ⟨h₃, h₄⟩ := h.bin_distance hw
  have h₅ := (mul_le_mul_of_nonneg_right h.ratios.padding (Nat.cast_nonneg s)).trans hs.upper
  constructor
  · exact_mod_cast (show 2 * (s : ℝ) ≤ latticeRadius (r (y 2) - o) by
      linarith [Nat.cast_nonneg (α := ℝ) s])
  · exact_mod_cast (show (latticeRadius (r (y 2) - o) : ℝ) + s ≤ U by
      linarith [Nat.cast_nonneg (α := ℝ) s, hU.lower])

variable [InnerProductSpace ℝ B] {e : Site}

/-- The centered triple channel at the physical widths, with all
integer radii chosen from the mesh. -/
theorem isolated (f : Transfer ν) (q : Calibration ν g.s.γ L) (h : Mesh a r v g f.b N R P L)
    (he : latticeRadius e ≤ 2) (hx : v (y 0) ≠ 0) (hi : g.isolated y 0 1)
    (hu : g.s.Level N u) (hd : g.s.bin d (dist (y 0) (y 1)))
    (hw : g.s.bin w (dist (y 1) (y 2))) (hfar : g.A * span y 0 1 2 ≤ u) :
    Prediction (Overlap.exteriorPrior a) (signals ν D R r e).ξ (y 0) (u / 2)
      ((signals ν D R r e).triple g y)
      (f.costConstant q * (g.s.width d ^ (-1 : ℝ) * g.s.width w ^ (-2 * g.s.γ) *
        u ^ (-g.s.γ))) := by
  have hsmall := (hi.2.2 (2 : Fin 3) (by decide) (by decide)).2.le.trans hw.2
  have hgap : g.A * dist (y 1) (y 2) ≤ u :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) g.A_pos.le).trans hfar
  obtain ⟨o, t, k, hp, ht, hk⟩ := h.inner_box hd
  have hwl : g.s.Level N (g.s.width w) := Or.inr ⟨w, rfl⟩
  obtain ⟨s, hs⟩ := h.far_radius hwl
  have hsep := hs.transfer h.ratios h.pos (stretch_bin hd hsmall) hk.upper
  obtain ⟨U, hU⟩ := enclosing_exists (h.ratios.one_le.trans (h.fine_at_bin w))
  obtain ⟨h₁, h₂⟩ := h.separated_third hw hp (f.mono_radius hsep) hs hU
  obtain ⟨T, hT⟩ := h.far_radius hu
  have hsep' := hT.transfer h.ratios h.pos (stretch_bin hw hgap) hU.upper
  have hoff : (latticeRadius (o - r (y 0)) : ℝ) ≤ u * R / P := by
    rw [radius_symm o]
    have h₀ : latticeRadius (r (y 0) - o) ≤ s :=
      ((Nat.le_add_right _ _).trans hp.left).trans (f.mono_radius hsep)
    refine (Nat.cast_le.mpr h₀).trans ?_
    rw [le_div_iff₀ h.ratios.pad_pos, mul_comm]
    have hw' : g.s.width w ≤ u := by
      have hA := mul_le_mul_of_nonneg_right g.large (g.s.width_pos w).le
      linarith [stretch_bin hw hgap, g.s.width_pos w]
    exact hs.upper.trans (mul_le_mul_of_nonneg_right hw' h.pos.le)
  have hf := h.free hx (level_le hu) (by linarith [h.ratios.pad, h.ratios.pad_pos, h.fine_at hu])
    (show u / 4 ≤ u / 2 by linarith [hu.pos]) hoff hT
  exact f.centered_signal q hi hf he hp hsep h₁ h₂ hsep' (h.small_depth ht)
    (h.far_depth hwl hs) (h.far_depth hu hT) (compare_small h.ratios ht hk)
    (compare_enclosing hs hU (show _ ≤ 1 * (g.s.width w * R) by simp)
      zero_le_one (by linarith [h.ratios.pad, h.ratios.pad_pos]))

end Mesh
end UniqueCFT.Lattice.Collision
end
