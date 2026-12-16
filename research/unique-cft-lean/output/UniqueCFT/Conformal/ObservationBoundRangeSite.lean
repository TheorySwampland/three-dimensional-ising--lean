module

public import UniqueCFT.Conformal.ObservationBoundRangeSupport
public import UniqueCFT.Conformal.ObservationBoundRangeBound
public import UniqueCFT.Lattice.ExternalField.ReportSet

/-!
The two local upper bounds and the reporting lower bound for the
lattice annulus. Visibility involves the full model and the genuinely
masked input. The two signs may differ.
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

open Overlap
open scoped RealInnerProductSpace

variable {n : ℕ} {t : ℝ}

namespace Report

variable (e : G.Report) (hg : G.ChartBounds) (hs : G.BandScale n c)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
include hg hs hlo hhi


theorem band_model_upper
    (hu : doseFactor ν p Δ (G.chartWidth c) (G.m n : ℝ)⁻¹ ≤ 2 * t)
    (j : Fin 3) (D : Finset Site) (i : ↥D)
    (hi : latticeRadius (i.val - G.bandOrigin n c j) ≤ 5 * G.bandWidth n c) :
    varianceScale ν (G.bandLength n c) * ‖boxArray D (e.site n j) i‖ ^ 2 ≤ 2048 * t := by
  refine ((e.boxArray_vectors n j D).dose_scaled_upper (hm := G.positive n)
    G.compactDose (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    s.L_pos.le (hg.signed_small j) (by linarith : 0 ≤ Δ) hhi
    (G.chartWidth_pos c) (by norm_num : (0 : ℝ) ≤ 16) i ?_).trans (by linarith only [hu])
  intro x hx he
  have hb := hg.band_preimage_close hs j (ChartBounds.norm_le_of_dose hx) (by rw [sampler, he]; exact hi)
  apply hg.dose_square_upper hlo hhi
  have h₀ : 0 ≤ (G.m n : ℝ)⁻¹ := by positivity
  linarith only [hb, h₀, norm_nonneg (x - G.centerAt c)]

theorem band_input_upper
    (hu : doseFactor ν p Δ (G.chartWidth c) (G.m n : ℝ)⁻¹ ≤ 2 * t)
    (j k : Fin 3) (A : Finset G.CellIndex) (D U : Finset Site) (i : ↥D)
    (hi : latticeRadius (i.val - G.bandOrigin n c j) ≤ 5 * G.bandWidth n c) (q : ↥U)
    (hq : ⟪boxArray D (e.site n j) i, boxArray U (e.maskedSite n A k) q⟫ ≠ 0) :
    varianceScale ν (G.bandLength n c) * ‖boxArray U (e.maskedSite n A k) q‖ ^ 2 ≤
      2048 * t := by
  have hv := e.boxArray_vectors n j D
  have hw := e.boxArray_masked_vectors n A k U
  obtain ⟨x, ⟨hx, he⟩, _, hq'⟩ := hv.common_point hw (i := i) (j := q)
    (Gibbs.sharesSupport_of_inner hq)
  refine (hw.dose_scaled_upper (hm := G.positive n)
    (G.compactDose.indicator (e.stable n A).measurable)
    (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    s.L_pos.le (hg.signed_small k) (by linarith : 0 ≤ Δ) hhi
    (G.chartWidth_pos c) (by norm_num : (0 : ℝ) ≤ 16) q ?_).trans (by linarith only [hu])
  intro y hy he'
  have hy' : G.dose y ≠ 0 := fun hz => hy (Set.indicator_apply_eq_zero.mpr fun _ => hz)
  have hb := hg.band_input_close hs j k (ChartBounds.norm_le_of_dose hx)
    (ChartBounds.norm_le_of_dose hy') (by rw [he]; exact hi) (hq'.trans he'.symm)
  apply hg.masked_dose_square_upper hlo hhi
  exact (mem_chartWindow_iff.mp hb).trans
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (G.chartWidth_pos c).le) (by norm_num))

theorem band_model_lower
    (hl : t / 2 ≤ doseFactor ν p Δ (G.chartWidth c) (G.m n : ℝ)⁻¹)
    (hc : c.val ∉ frozen G.N G.M G.K)
    (j : Fin 3) (D : Finset Site) (i : ↥D)
    (hi : i ∈ Mixing.reportSet D (G.bandOrigin n c j) (G.bandWidth n c)
      (5 * G.bandWidth n c) (G.bandWidth n c)) :
    t / 32 ≤ varianceScale ν (G.bandLength n c) * ‖boxArray D (e.site n j) i‖ ^ 2 := by
  obtain ⟨_, hd, hev⟩ := Mixing.mem_reportSet.mp hi
  refine le_trans ?_ ((e.boxArray_vectors n j D).dose_scaled_lower (hm := G.positive n)
    G.compactDose (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    s.L_pos.le (hg.signed_small j) (by linarith : 0 ≤ Δ) hhi
    (G.chartWidth_pos c) (by norm_num : (0 : ℝ) < 1 / 16)
    (fun a => Int.even_iff.mpr (hev a)) ?_)
  · linarith only [hl]
  intro y hy
  have h₁ : (G.sampler n).site y = i.val := hy
  obtain ⟨x, hx, he⟩ := hg.band_inverse hs j (y := y)
    (by rw [h₁]; exact (Nat.le_add_right _ _).trans hd)
  exact ⟨x, he, hg.dose_square_lower hlo hhi hc hx⟩

end Report

end UniqueCFT.Observation.Spin.AlignedGrid
end
