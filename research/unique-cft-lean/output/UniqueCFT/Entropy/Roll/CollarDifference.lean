module

public import UniqueCFT.Entropy.Roll.CollarProbe
import Mathlib.Analysis.Real.Pi.Bounds

/-! Pay simultaneously for the two polar intervals deleted between
two positive cutoffs. Both sides use the same slope and the same
uniform unit-radius probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Real Set ArcLoop Geometry.Collar.Probe MeasureTheory
open Geometry.Roll.Linear (live Run)

variable {S : Finset Site → ℝ} {M N R r b δ h ℓ ψ y : ℝ}

def edgeBand (S : Finset Site → ℝ) (N R r ψ b δ : ℝ) (i : Bool) :=
  ∫ φ in Ioc δ b, capSample S N R r (fun φ => if i then φ else π-φ) ψ φ

theorem split_collar (hs : StripEntropy S M) (hg : Gap (N*R+N*r) (N*r))
    (g : Valid b δ) (ψ : ℝ) :
    interior S N R r ψ (2*δ) - interior S N R r ψ (2*b) =
      edgeBand S N R r ψ b δ true + edgeBand S N R r ψ b δ false := by
  have he : δ ≤ b := by linarith only [g.cut.2,g.width.1]
  have hp : 2*b ≤ π := by linarith only [g.width.2,pi_gt_three]
  rw [interior_eq hs hg _ (by linarith only [he,hp]),interior_eq hs hg _ hp,
    Geometry.Cap.interior_diff _ (by linarith only [g.cut.1]) (by linarith only [he]) hp,
    mul_div_cancel_left₀ δ two_ne_zero, mul_div_cancel_left₀ b two_ne_zero,
    intervalIntegral.integral_of_le he,intervalIntegral.integral_of_le he]
  rfl

theorem edgeBand_integrable (hs : StripEntropy S M) (g : Short r b δ ℓ)
    (N R ψ : ℝ) (i : Bool) :
    IntervalIntegrable (fun s => edgeBand S N (R+slope b δ*s) (r-slope b δ*s) ψ b δ i)
      volume 0 ℓ := by
  have hm : Measurable (fun φ : ℝ => if i then φ else π-φ) := by
    cases i
    · exact measurable_const.sub measurable_id
    exact measurable_id
  exact g.run.sample_integrable hs hm N R ψ δ b

theorem interior_integrable (hs : StripEntropy S M) (g : Short r b δ ℓ)
    (N R ψ β : ℝ) :
    IntervalIntegrable (fun s => interior S N (R+slope b δ*s) (r-slope b δ*s) ψ β)
      volume 0 ℓ :=
  g.run.sample_integrable hs measurable_id N R ψ (β/2) (π-β/2)

theorem collar_difference (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R) (hg' : R ≤ 2*r) (hp : ψ ∈ Icc 0 (π/2))
    (g : Short 1 b δ h) (hℓ : ℓ ∈ Icc 0 (r*h)) (hy : 4*ℓ ≤ y*r) :
    b/16*((∫ s in (0:ℝ)..ℓ, interior S N (R+slope b δ*s) (r-slope b δ*s) ψ (2*δ)) -
      (∫ s in (0:ℝ)..ℓ, interior S N (R+slope b δ*s) (r-slope b δ*s) ψ (2*b))) ≤
    2*(probeFee S (N*r) b δ h +
      π*(∫ s in (0:ℝ)..ℓ, N^2*(r-slope b δ*s)*Guard.remoteLoss S y
        (Geometry.Collar.Probe.margin b δ) (N*(r-slope b δ*s)))) := by
  have hu := unit_short g hr hℓ
  have hc (i : Bool) := (shortCollar hs hf hn hg hg' hp i hu hy).trans
    (add_le_add (normalized_probe hs hn g hr hℓ) le_rfl)
  have ht : (∫ s in (0:ℝ)..ℓ, interior S N (R+slope b δ*s) (r-slope b δ*s) ψ (2*δ)) -
      (∫ s in (0:ℝ)..ℓ, interior S N (R+slope b δ*s) (r-slope b δ*s) ψ (2*b)) =
      (∫ s in (0:ℝ)..ℓ, edgeBand S N (R+slope b δ*s) (r-slope b δ*s) ψ b δ true) +
      (∫ s in (0:ℝ)..ℓ, edgeBand S N (R+slope b δ*s) (r-slope b δ*s) ψ b δ false) := by
    rw [← intervalIntegral.integral_sub (interior_integrable hs hu N R ψ _) (interior_integrable hs hu N R ψ _),
      ← intervalIntegral.integral_add (edgeBand_integrable hs hu N R ψ _) (edgeBand_integrable hs hu N R ψ _),
      intervalIntegral.integral_of_le hℓ.1,intervalIntegral.integral_of_le hℓ.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h'
    have hd := hu.run.scaled_gap hn hg (Ioc_subset_Icc_self h')
    apply split_collar hs _ g.toValid ψ
    rw [show N*(R+slope b δ*s)+N*(r-slope b δ*s) = N*R+N*r by ring]
    exact hd
  rw [ht,mul_add,two_mul]
  exact add_le_add (hc true) (hc false)

end UniqueCFT.Entropy.Sweep.Roll
end
