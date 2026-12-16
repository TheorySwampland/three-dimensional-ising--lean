module

public import UniqueCFT.Selection.PotentialFubini
public import UniqueCFT.Selection.PotentialTail
import Mathlib.Tactic.Linarith

/-! Transfer the one-sided loop estimate from a fixed physical-angle
band to a fixed aperture table. The tested angular upper bound may
hold almost everywhere in the band. A separate square estimate
replaces the compact radius test by the full reference mean. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology Interval

variable {α a b B r : ℝ} {χ F G J : ℝ × ℝ → ℝ}

/-- Integrated partial derivatives are bounded by the time derivative
at this single center. No quiet-window assumption is needed. -/
theorem RadiusData.flux_le (hf : RadiusData α a b F) (hα : 0 < α) {t : ℝ}
    (h : SquareSlope (radiusAverage α F t) G J a b r) :
    (∫ z, G z + J z ∂labelSquare a b) ≤ deriv (radiusTable α a b F) t := by
  have hs : SquareSlope
      (labelAverage α volume (fun u => u - t) (F ∘ logRadii) 0) G J a b r := by
    rw [radiusAverage.translate, add_zero]
    exact h
  have hu := labelAverage.flux_le (M := radiusTable α a b F) hα
    (show Measurable (fun u => u - t) by fun_prop) (hf.center hα t)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (fun s _ => radiusTable.translate _ _ _ _ _ s) (hf.differentiable hα _) hs
    (Eventually.of_forall fun u => Eventually.of_forall fun z _ => by
      rw [radiusAverage.translate, radiusAverage.translate, ← add_assoc, radiusAverage.diagonal])
  rwa [add_zero] at hu

/-- Fixed-aperture cost of changing the radius density. -/
theorem RadiusData.weighted_gap (hf : RadiusData α a b F) (hα : 0 < α) {t : ℝ}
    (hc : LabelTest χ a b B) (h : SquareSlope (radiusAverage α F t) G J a b r) :
    |weightedTable α a b χ F t - radiusTable α a b F t| ≤
      B * (b - a) * (deriv (radiusTable α a b F) t + 4 * r) := by
  have hflux := hf.flux_le hα h
  rw [hf.weighted_square hα hc, hf.mean hα h.width]
  exact (h.weighted hc.nonneg hc.integrable hc.mass hc.bound).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hflux _)
      (mul_nonneg hc.nonneg (sub_nonneg.mpr h.width.le)))

/-- Weighted work at the selected aperture. V is the normalized-coordinate
density of the nonnegative angular remainder. -/
def angularWork (V : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (ε t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, V u * W t (ε * u)

variable {D K L : ℝ} {V : ℝ → ℝ} {W : ℝ → ℝ → ℝ}

/-- Transfer the bound on the band to the entire weighted table.
No assumption about the work at a specific angle is needed. -/
theorem AngularProfile.weighted_upper (P : AngularProfile) (i : ℕ) (t : ℝ)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hj : IntervalIntegrable (fun u => V u * W t (P.scale i * u)) volume 0 1)
    (hv : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ V u ∧ P.ρ u ≤ D * V u ∧ 0 ≤ W t (P.scale i * u))
    (hu : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      fixedAngle P.α P.a P.b χ P.U t β ≤ K + L * W t β) :
    weightedTable P.α P.a P.b χ (P.raw i) t ≤
      K + angleCost P.p * (L * D) * angularWork V W (P.scale i) t := by
  have hε := P.admissible i
  have hm := P.bounds.fixed_mono P.kernel hc hn t
  obtain ⟨hi, he⟩ := P.bounds.fubini P.density P.measurable hε P.kernel hc hn t
  refine le_trans he.symm.le (P.density.tail_cost hε.1 hD hL ?_ hi hj hv hu)
  intro x hx y hy hxy
  have hmem (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : P.scale i * u ∈ Ioc 0 P.η :=
    ⟨mul_pos hε.1 hu.1, (mul_le_of_le_one_right hε.1.le hu.2).trans hε.2⟩
  exact hm (hmem _ hx) (hmem _ hy) (mul_le_mul_of_nonneg_left hxy hε.1.le)

/-- Fixed-scale one-sided comparison after both changes of test. -/
theorem AngularProfile.upper (P : AngularProfile) (i : ℕ) (t : ℝ)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hj : IntervalIntegrable (fun u => V u * W t (P.scale i * u)) volume 0 1)
    (hv : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ V u ∧ P.ρ u ≤ D * V u ∧ 0 ≤ W t (P.scale i * u))
    (hu : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      fixedAngle P.α P.a P.b χ P.U t β ≤ K + L * W t β)
    (hs : SquareSlope (radiusAverage P.α (P.raw i) t) G J P.a P.b r) :
    P.table i t ≤ K + angleCost P.p * (L * D) * angularWork V W (P.scale i) t +
      B * (P.b - P.a) * (deriv (P.table i) t + 4 * r) := by
  have he := P.weighted_upper i t hc hn hD hL hj hv hu
  have hz := (abs_le.mp ((P.data i).weighted_gap P.kernel hc hs)).1
  change -(B * (P.b - P.a) * (deriv (P.table i) t + 4 * r)) ≤
    weightedTable P.α P.a P.b χ (P.raw i) t - P.table i t at hz
  linarith only [he, hz]

end UniqueCFT.Selection
end
