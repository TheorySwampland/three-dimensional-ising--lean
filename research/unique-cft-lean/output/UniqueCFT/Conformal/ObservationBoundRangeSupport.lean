module

public import UniqueCFT.Conformal.ObservationBoundRangeRing
public import UniqueCFT.Conformal.ObservationBoundRangeBox
import Mathlib.Tactic.Ring

/-!
Lattice support of the switched tile and of its enclosing window.
The estimates include the rounding of the transformed center and the
crossing of an input cell over a model-cell boundary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {c : G.CellIndex} {x : Space}

variable {n : ℕ}

namespace ChartBounds

variable (hg : G.ChartBounds)
include hg


theorem signed_small (j : Fin 3) :
    |signedStep s.h j| * s.L ≤ 1 / 8 := by
  have h : |signedStep s.h j| ≤ s.h := by
    fin_cases j <;> simp [signedStep, s.hh.le, abs_of_pos s.hh]
  exact (mul_le_mul_of_nonneg_right h s.L_pos.le).trans hg.small

omit hg in
theorem norm_le_of_dose (hx : G.dose x ≠ 0) : ‖x‖ ≤ s.L := by
  have hm : x ∈ Metric.closedBall (0 : Point 2) s.L :=
    by_contra fun hn => hx (G.compactDose.outside _ hn)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hm

variable (hs : G.BandScale n c)
include hs

theorem cell_near (j : Fin 3) (hx : x ∈ (gridMask G.N G.M G.K).cell c) :
    latticeRadius ((G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) x) -
      G.bandOrigin n c j) ≤ G.bandWidth n c := by
  have hx' : ‖x‖ ≤ s.L := by
    rw [← G.radius, layerRadius]
    exact norm_le_of_cube (by positivity) (gridMask_cell_subset G.N_pos _ c hx)
  have hm := inv_pos.mpr (Nat.cast_pos.mpr (G.positive n) : (0 : ℝ) < G.m n)
  have hd := (time_map_dist s.L_pos.le (hg.signed_small j) hx' (G.centerAt_le c)).1
  have ht : dist x (G.centerAt c) ≤ G.chartWidth c / 2 := by
    rw [dist_eq_norm]
    exact tile_center_dist (G.chartWidth_pos c) hx
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_right₀ hm).mp
  refine (sampled_dist (G.sampler n) hm _ _).1.trans ?_
  linarith only [hd, ht, hs.inner_scale]

theorem band_preimage_close (j : Fin 3) (hx : ‖x‖ ≤ s.L)
    (hi : latticeRadius ((G.sampler n).site
      (specialMap (timeParameter (signedStep s.h j)) x) - G.bandOrigin n c j) ≤
      5 * G.bandWidth n c) :
    ‖x - G.centerAt c‖ + 16 * (G.m n : ℝ)⁻¹ ≤ (G.M : ℝ) * G.chartWidth c := by
  let y := specialMap (timeParameter (signedStep s.h j)) x
  let z := specialMap (timeParameter (signedStep s.h j)) (G.centerAt c)
  have hm := inv_pos.mpr (Nat.cast_pos.mpr (G.positive n) : (0 : ℝ) < G.m n)
  have hi' : (latticeRadius ((G.sampler n).site y - (G.sampler n).site z) : ℝ) ≤
      5 * (G.bandWidth n c : ℝ) := by exact_mod_cast hi
  have hd : dist x (G.centerAt c) ≤ 8 * dist y z :=
    (time_map_dist s.L_pos.le (hg.signed_small j) hx (G.centerAt_le c)).2
  rw [← dist_eq_norm]
  linarith only [hd, (sampled_dist (G.sampler n) hm y z).2, hs.outer_scale,
    mul_le_mul_of_nonneg_left hi' hm.le]

theorem band_inverse (j : Fin 3) {y : Point 2}
    (hi : latticeRadius ((G.sampler n).site y - G.bandOrigin n c j) ≤ 5 * G.bandWidth n c) :
    ∃ x ∈ G.chartWindow c, specialMap (timeParameter (signedStep s.h j)) x = y := by
  let z := specialMap (timeParameter (signedStep s.h j)) (G.centerAt c)
  have hm := inv_pos.mpr (Nat.cast_pos.mpr (G.positive n) : (0 : ℝ) < G.m n)
  have hi' : (latticeRadius ((G.sampler n).site y - (G.sampler n).site z) : ℝ) ≤
      5 * (G.bandWidth n c : ℝ) := by exact_mod_cast hi
  have hd : 8 * dist y z ≤ (G.M : ℝ) * G.chartWidth c := by
    linarith only [(sampled_dist (G.sampler n) hm y z).2, hs.outer_scale, hm,
      mul_le_mul_of_nonneg_left hi' hm.le]
  have he : ‖z‖ ≤ 3 * s.L :=
    G.regular.image j _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using G.centerAt_le c)
  have hy : dist y z ≤ s.L / 4 := by linarith only [hg.width_M_le c, hd, s.L_pos]
  obtain ⟨v, hv, hdist⟩ := time_preimage s.L_pos.le (hg.signed_small j) (G.centerAt_le c) he hy
  exact ⟨v, mem_chartWindow_iff.mpr (by rw [← dist_eq_norm]; exact hdist.trans hd), hv⟩

theorem band_input_close (j k : Fin 3) {y : Point 2} (hx : ‖x‖ ≤ s.L) (hy : ‖y‖ ≤ s.L)
    (hi : latticeRadius ((G.sampler n).site
      (specialMap (timeParameter (signedStep s.h j)) x) - G.bandOrigin n c j) ≤
      5 * G.bandWidth n c)
    (he : (G.sampler n).site (specialMap (timeParameter (signedStep s.h k)) x) =
      (G.sampler n).site (specialMap (timeParameter (signedStep s.h k)) y)) :
    y ∈ G.chartWindow c := by
  have hm := inv_pos.mpr (Nat.cast_pos.mpr (G.positive n) : (0 : ℝ) < G.m n)
  have hd := (time_map_dist s.L_pos.le (hg.signed_small k) hx hy).2
  have ht := (sampled_dist (G.sampler n) hm (specialMap (timeParameter (signedStep s.h k)) x)
    (specialMap (timeParameter (signedStep s.h k)) y)).2
  rw [he, sub_self] at ht
  have hz : latticeRadius 0 = 0 := by simp [latticeRadius]
  rw [hz, Nat.cast_zero, mul_zero, add_zero] at ht
  rw [mem_chartWindow_iff, ← dist_eq_norm]
  have hb := hg.band_preimage_close hs j hx hi
  rw [← dist_eq_norm] at hb
  have h := dist_triangle y x (G.centerAt c)
  rw [dist_comm y x] at h
  linarith only [h, ht, hd, hb]

end ChartBounds

namespace Report

variable (e : G.Report)

/-- A site outside the inner radius sees no signal on the switched tile. -/
theorem boxArray_cell_zero (hg : G.ChartBounds) (hs : G.BandScale n c)
    (j : Fin 3) (D : Finset Site) (i : ↥D)
    (hi : G.bandWidth n c < latticeRadius (i.val - G.bandOrigin n c j)) :
    ∀ᵐ x ∂(volume : Measure Space), x ∈ (gridMask G.N G.M G.K).cell c →
      (boxArray D (e.site n j) i).val x = 0 := by
  filter_upwards [e.boxArray_vectors n j D i] with x hx
  intro he
  have hn : (G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) x) ≠ i.val := by
    intro h
    have hb := hg.cell_near hs j he
    rw [h] at hb
    exact hi.not_ge hb
  exact hx.trans (by simp [siteProfile, hn])

/-- A site in the outer radius sees no signal outside the chart window. -/
theorem boxArray_window_zero (hg : G.ChartBounds) (hs : G.BandScale n c)
    (j : Fin 3) (D : Finset Site) (i : ↥D)
    (hi : latticeRadius (i.val - G.bandOrigin n c j) ≤ 5 * G.bandWidth n c) :
    ∀ᵐ x ∂(volume : Measure Space), x ∉ G.chartWindow c →
      (boxArray D (e.site n j) i).val x = 0 := by
  filter_upwards [e.boxArray_vectors n j D i] with x hx
  intro he
  refine hx.trans ?_
  by_cases hz : G.dose x = 0
  · simp [siteProfile, hz]
  have hn : (G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) x) ≠ i.val := by
    intro h
    have hb := hg.band_preimage_close hs j (ChartBounds.norm_le_of_dose hz) (by rw [h]; exact hi)
    apply he
    rw [mem_chartWindow_iff]
    exact (le_add_of_nonneg_right (by positivity)).trans hb
  simp [siteProfile, hn]

end Report

end UniqueCFT.Observation.Spin.AlignedGrid
end
