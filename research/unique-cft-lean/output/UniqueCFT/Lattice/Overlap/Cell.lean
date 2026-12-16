module

public import UniqueCFT.Observation.Overlap.Cell
public import UniqueCFT.Lattice.Overlap.GridBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Geometry and strength of the additional Gaussian report used to
measure a signed overlap. The window measure may be any submeasure of
volume, including an arbitrary measurable restriction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {D : Finset Site} {R u γ c L : ℝ}
    {μ : Measure (Point 2)} {r : Point 2 → ↥D}

/-- One cell has volume at most the cube of twice the sampling error.
This includes partial cells along a window boundary. -/
theorem grid_cellWeight_le (hR : 0 < R) (hm : μ ≤ volume)
    (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) (i : ↥D) :
    cellWeight μ r i ≤ 8 / R ^ 3 := by
  let z := latticePoint R⁻¹ i.val
  have he : {x | r x = i} ≤ᵐ[μ] Metric.closedBall z R⁻¹ := by
    filter_upwards [hr] with x hx hi
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    change r x = i at hi
    rwa [hi] at hx
  have hvol := (measure_mono_ae he).trans (hm _)
  rw [Real.volume_pi_closedBall z (inv_pos.mpr hR).le, Fintype.card_fin] at hvol
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp
  ring

/-- A diameter bound on almost all positions gives a bound on every
pair of active sites, even if the region is not closed. -/
theorem activeSites_diameter (hR : 0 < R) (hs : 1 ≤ u * R)
    (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * u)
    (i j : ↥(activeSites μ r)) :
    (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ (L + 2) * (u * R) := by
  obtain ⟨x, hx, hx', hx''⟩ := activeSites_witness i (hr.and hdiam)
  obtain ⟨y, hy, hy', hxy⟩ := activeSites_witness j (hr.and hx'')
  rw [hx] at hx'
  rw [hy] at hy'
  let a := latticePoint R⁻¹ i.val.val
  let b := latticePoint R⁻¹ j.val.val
  have he : b - a = R⁻¹ • latticePoint 1 (j.val.val - i.val.val) := by
    ext k
    simp [b, a, latticePoint, mul_sub]
  have hn : ‖b - a‖ = R⁻¹ * (latticeRadius (j.val.val - i.val.val) : ℝ) := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), latticeRadius_cast]
  have hb : ‖b - a‖ ≤ R⁻¹ + (L * u + R⁻¹) := by
    apply (norm_sub_le_norm_sub_add_norm_sub b y a).trans
    apply add_le_add hy'
    apply (norm_sub_le_norm_sub_add_norm_sub y x a).trans
    rw [norm_sub_rev x a]
    exact add_le_add hxy hx'
  rw [hn, inv_mul_le_iff₀ hR] at hb
  apply hb.trans
  rw [mul_add, mul_add, mul_inv_cancel₀ hR.ne']
  linarith only [hs]

/-- Auxiliary orthogonal direction at one active site. -/
abbrev auxiliary (ν : CriticalState) (R γ c u : ℝ) (μ : Measure (Point 2))
    (r : Point 2 → ↥D) : ↥(activeSites μ r) → CellSpace μ r :=
  cellDirection μ r (Collision.dose γ c u) (axialCorrelation ν ⌊R⌋₊)

theorem auxiliary_orthogonal (ν : CriticalState) (R γ c u : ℝ) (μ : Measure (Point 2))
    (r : Point 2 → ↥D) : Signal.Orthogonal (auxiliary ν R γ c u μ r) :=
  cellDirection_orthogonal _ _ _ _

theorem auxiliary_sq_le (ν : CriticalState) (γ : ℝ) (hR : 0 < R)
    (hc : 0 < c) (hu : 0 < u) (hm : μ ≤ volume)
    (hr : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹)
    (i : ↥(activeSites μ r)) :
    ‖auxiliary ν R γ c u μ r i‖ ^ 2 ≤
      8 * c * u ^ (2 * γ - 3) / varianceScale ν R := by
  have hd : 0 < Collision.dose γ c u := Collision.dose_pos hc hu
  rw [auxiliary, cellDirection_sq hd.le (axial_pos ν R)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (grid_cellWeight_le hR hm hr i.val) hd.le) (axial_pos ν R).le).trans_eq
  unfold Collision.dose varianceScale
  rw [← mul_div_assoc, div_div]
  ring

/-- The auxiliary Gram matrix realizes the overlap with exactly the
specified scale multiplier. -/
theorem auxiliary_inner [IsFiniteMeasure μ] (ν : CriticalState) (γ R : ℝ)
    (hc : 0 < c) (hu : 0 < u) (mr : Measurable r) (σ τ : ↥D → Bool) :
    let S := Signal.linear (auxiliary ν R γ c u μ r)
      (Gibbs.spin (Subtype.val : ↥(activeSites μ r) → ↥D))
    ⟪S σ, S τ⟫ = Collision.dose γ c u * windowProduct μ (gridSignal ν R r) σ τ :=
  cellDirection_inner (μ := μ) (r := r) (d := Collision.dose γ c u)
    (q := axialCorrelation ν ⌊R⌋₊) (Ω := ↥D → Bool) (fun i σ => DSS.sgn (σ i)) mr
    (Collision.dose_pos hc hu).le (axial_pos ν R) σ τ

end UniqueCFT.Overlap
end
