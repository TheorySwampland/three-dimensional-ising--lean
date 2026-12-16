module

public import UniqueCFT.Selection.PotentialEnvelope
import Mathlib.Tactic.Linarith

/-! The two independent radius bounds imply the slice errors required
by the endpoint calculation. Only almost every line is used, and the
threshold for each aperture can be chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

/-- A pair of integrable partial derivatives, with absolute continuity
along almost every coordinate line. -/
structure RadiusDerivatives (A G H : ℝ × ℝ → ℝ) (a b : ℝ) : Prop where
  first : Integrable G (labelSquare a b)
  second : Integrable H (labelSquare a b)
  horizontal : ∀ᵐ y ∂uniformLabel a b, AbsolutelyContinuousOnInterval (fun x => A (x, y)) a b ∧
    ∀ᵐ x ∂uniformLabel a b, G (x, y) = deriv (fun u => A (u, y)) x
  vertical : ∀ᵐ x ∂uniformLabel a b, AbsolutelyContinuousOnInterval (fun y => A (x, y)) a b ∧
    ∀ᵐ y ∂uniformLabel a b, H (x, y) = deriv (fun u => A (x, u)) y

theorem RadiusData.label_integrable {α a b : ℝ} {F : ℝ × ℝ → ℝ} (h : RadiusData α a b F)
    (hα : 0 < α) (t : ℝ) : Integrable (radiusAverage α F t) (labelSquare a b) := by
  have hi : Integrable (fun z => timeKernel α (z.2 - t) * F (logRadii z))
      ((labelSquare a b).prod volume) := (h.center hα t).integrable
  apply hi.integral_prod_left.congr
  refine Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [timeKernel, abs_sub_comm u t, logRadii]

theorem RadiusDerivatives.square {A G H : ℝ × ℝ → ℝ} {a b r : ℝ}
    (h : RadiusDerivatives A G H a b) (hab : a < b) (hr : 0 ≤ r)
    (hi : Integrable A (labelSquare a b))
    (hl : ∀ᵐ z ∂labelSquare a b, -r ≤ G z ∧ -r ≤ H z) :
    SquareSlope A G H a b r := by
  have := uniformLabel.probability hab
  unfold labelSquare at hl
  refine ⟨hab, hr, hi, h.first, h.second, ?_, ?_⟩
  · have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
    filter_upwards [h.horizontal, hs] with y hy hsy
    exact ⟨hy.1, hy.2, hsy.mono fun _ hx => hx.1⟩
  · filter_upwards [h.vertical, Measure.ae_ae_of_ae_prod hl] with x hx hsx
    exact ⟨hx.1, hx.2, hsx.mono fun _ hy => hy.2⟩

namespace FiniteArm

/-- The two independent radius derivatives before using a lower bound
on the retained slope. The error need only hold on a late tail for each
fixed aperture, without any common rate of approach. -/
structure PartialTransport (P : AngularProfile) (S : ℝ → ℝ → ℝ)
    (x J : ℝ → ℝ) (K r : ℝ) : Prop where
  cost : 0 ≤ K
  exponent : 0 < r
  lower : ∀ᶠ i in atTop, ∀ᶠ t in atTop, ∃ G H : ℝ × ℝ → ℝ,
    RadiusDerivatives (radiusAverage P.α (P.raw i) t) G H P.a P.b ∧
      ∀ᵐ z ∂labelSquare P.a P.b,
        π/2 * (S (P.scale i) (t + z.1) - x (t + z.1)) -
          K * P.scale i ^ r * (1 + J t) ≤ G z ∧
        π/2 * (S (P.scale i) (t + z.2) - x (t + z.2)) -
          K * P.scale i ^ r * (1 + J t) ≤ H z

variable {P : AngularProfile} {S : ℝ → ℝ → ℝ} {x J : ℝ → ℝ} {K C r ν : ℝ}

/-- Pay for both derivative errors using a common power-law lower bound
for the shifted retained slope. -/
theorem PartialTransport.slices (h : PartialTransport P S x J K r)
    (hl : LateLower (fun ε t => S ε t - x t) P.η C ν)
    (hC : 0 ≤ C) (hJ : ∀ t, 0 ≤ J t) :
    ∀ᶠ i in atTop, ∀ᶠ t in atTop, ∃ G H : ℝ × ℝ → ℝ,
      SquareSlope (radiusAverage P.α (P.raw i) t) G H P.a P.b
        (π / 2 * (C * P.scale i ^ ν) + K * P.scale i ^ r * (1 + J t)) := by
  filter_upwards [h.lower] with i hi
  have hε := P.admissible i
  filter_upwards [hi, hl.shift P.a hε.1] with t ht ht'
  obtain ⟨G, H, hd, hb⟩ := ht
  have hK := h.cost
  have he := hε.1
  have hj := hJ t
  refine ⟨G, H, hd.square P.bounds.width (by positivity)
    ((P.data i).label_integrable P.kernel t) ?_⟩
  filter_upwards [labelSquare.interior P.a P.b, hb] with z hz h₁
  have hlo (y : ℝ) (hy : P.a ≤ y) := mul_le_mul_of_nonneg_left
    (ht' (P.scale i) ⟨le_rfl, hε.2⟩ y hy) (half_pos pi_pos).le
  exact ⟨by linarith only [hlo _ hz.1.1.le, h₁.1], by linarith only [hlo _ hz.2.1.le, h₁.2]⟩

end FiniteArm
end UniqueCFT.Selection
end
