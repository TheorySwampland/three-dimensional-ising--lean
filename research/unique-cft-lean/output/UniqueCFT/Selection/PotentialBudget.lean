module

public import UniqueCFT.Selection.PotentialRadiusLimit
import Mathlib.Tactic.Linarith

/-! The error in the coordinate derivative estimate may contain a large
nonnegative convolution. At a center where the table derivative is
bounded, a single comparison there controls that convolution throughout
the unit test window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

variable {a b r r' α s u : ℝ} {f g : ℝ → ℝ} {A G J : ℝ × ℝ → ℝ}

theorem SliceSlope.weaken (h : SliceSlope f g a b r) (hr : r ≤ r') :
    SliceSlope f g a b r' :=
  ⟨h.ac, h.derivative, h.lower.mono fun _ hz => (neg_le_neg hr).trans hz⟩

theorem SquareSlope.weaken (h : SquareSlope A G J a b r) (hr : r ≤ r') :
    SquareSlope A G J a b r' :=
  ⟨h.width, h.nonneg.trans hr, h.integrable, h.first, h.second,
    h.horizontal.mono fun _ hx => hx.weaken hr, h.vertical.mono fun _ hx => hx.weaken hr⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ H : Ω → ℝ}

/-- All shifts of magnitude at most one increase a nonnegative smoothed
quantity by at most the exponential comparison factor. -/
theorem timeAverage.local_compare (hα : 0 < α) (hs : |s| ≤ 1)
    (hn : ∀ᵐ z ∂μ, 0 ≤ H z)
    (hi : Integrable (fun z => timeKernel α (u - ξ z) * H z) μ) :
    timeAverage α μ ξ H (u + s) ≤ Real.exp α * timeAverage α μ ξ H u := by
  unfold timeAverage
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul (Real.exp α)) ?_
  · exact hn.mono fun _ hz => mul_nonneg (timeKernel_nonneg hα _) hz
  · filter_upwards [hn] with z hz
    rw [← mul_assoc, add_sub_right_comm]
    exact mul_le_mul_of_nonneg_right (timeKernel_add hα hs _) hz

variable {F : ℕ → ℝ × ℝ → ℝ} {T : ℕ → ℕ} {e w : ℕ → ℝ} {Z : ℕ → ℝ → ℝ}
  {B C : ℝ}

/-- Absorb a variable envelope into a scalar loss sequence at every
quiet center. No bound on the envelope at arbitrary late times is used. -/
theorem QuietSlices.of_envelope
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hs : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) ≤ v → ∃ G J : ℝ × ℝ → ℝ,
      SquareSlope (radiusAverage α (F i) v) G J a b (e i + w i * (1 + Z i v)))
    (hz : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) ≤ v →
      Z i v ≤ C * (1 + deriv (radiusTables α a b F i) v))
    (hcomp : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) + 1 ≤ v →
      ∀ s ∈ Icc (-1 : ℝ) 1, Z i (v + s) ≤ B * Z i v) :
    QuietSlices α a b F T (fun i => e i + w i * (1 + B * (C * 2))) := by
  unfold QuietSlices
  filter_upwards [hw, hs, hz, hcomp] with i hi hi' hzi hci
  intro v hv hd s hwin
  obtain ⟨G, J, hg⟩ := hi' (v + s) (by linarith only [hv, hwin.1])
  have hcenter := (hzi v (by linarith only [hv])).trans
    (mul_le_mul_of_nonneg_left (show 1 + deriv (radiusTables α a b F i) v ≤ 2 by
      linarith only [hd]) hC)
  have hbound := (hci v hv s hwin).trans (mul_le_mul_of_nonneg_left hcenter hB)
  exact ⟨G, J, hg.weaken (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hbound 1) hi) _)⟩

/-- The aperture-dependent coefficient of the envelope and the base
error may vanish at different rates. -/
theorem QuietSlices.exists_loss (he : Tendsto e atTop (𝓝 0)) (hw₀ : Tendsto w atTop (𝓝 0))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hs : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) ≤ v → ∃ G J : ℝ × ℝ → ℝ,
      SquareSlope (radiusAverage α (F i) v) G J a b (e i + w i * (1 + Z i v)))
    (hz : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) ≤ v →
      Z i v ≤ C * (1 + deriv (radiusTables α a b F i) v))
    (hcomp : ∀ᶠ i in atTop, ∀ v : ℝ, (T i : ℝ) + 1 ≤ v →
      ∀ s ∈ Icc (-1 : ℝ) 1, Z i (v + s) ≤ B * Z i v) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ QuietSlices α a b F T r :=
  ⟨_, by simpa only [zero_mul, add_zero] using he.add (hw₀.mul_const (1 + B * (C * 2))),
    QuietSlices.of_envelope hB hC hw hs hz hcomp⟩

end UniqueCFT.Selection
end
