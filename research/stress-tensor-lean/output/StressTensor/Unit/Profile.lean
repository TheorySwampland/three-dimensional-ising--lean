module

public import StressTensor.Unit.Main
public import StressTensor.Unit.Compact
public import StressTensor.Affine.Character
public import StressTensor.Affine.Estimate
public import StressTensor.Mirror.Propagation

/-! Assembly at the actual rounded affine cells. The compact limit and
one retained one-ring progression are used separately from the estimates
on the affine cells. The signed window comparison makes no use of the
final three-point formula or of an already calibrated stress tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer StressTensor.Mirror StressTensor.Measurement
open StressTensor.Affine (profile profile_covariant)
open scoped Topology

variable {b κ δ τ l ω : ℝ} {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {μ η : FieldLaw} {p : NormalizationTest}
    {a : ℕ → ℝ} {W : Joint.ShellData η}

theorem profile_radius (h : Regime l ω δ τ) (A : Tensor) :
    Tendsto (profile ν l ω A).radius atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [(width_tendsto h.width_lt_one).eventually (eventually_ge_atTop r),
    (Affine.cutoff_tendsto h).eventually (eventually_ge_atTop 1)] with S hs hc
  exact hs.trans (le_mul_of_one_le_right (width_pos l S).le hc)

theorem profile_frame (j : Channel) : j.frame = Affine.frame j := by cases j <;> rfl

theorem profile_character (j : Channel) (S : ℝ) :
    Character j.frame ((profile ν l ω j.polarization).value S) := by
  rw [profile_frame]
  exact Affine.profile_character ν l ω j S

/-- A single common-line estimate for the entire mirror sector is
sufficient; no extra fit specialized to the affine scores is needed. -/
theorem profile_fit (j : Channel) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : Regime l ω (δ / 2) τ) (hb : Admissible b κ δ)
    (hy : ∀ᶠ t : ℝ in atTop, 0 < ‖forecast ν j.support t‖ ∧
      threshold b κ * ‖forecast ν j.support t‖ ≤ ‖forecast ν j.support (b * t)‖)
    (hc : CompactLine ν j.frame b H (leading b) (remainder b δ)) :
    (profile ν l ω j.polarization).MirrorFit ν j (δ / 2) :=
  Cell.MirrorFit.of_compact hb (profile_radius h _)
    (Eventually.of_forall (profile_character j)) hy hc

/-- Once strong transfer is available, the first two inputs are entirely
about the limiting continuum double-mirror sector and a single growing
geometric progression of the raw one-ring observable. -/
theorem profile_estimate (j : Channel)
    (hη : IsFullScalingLimit ν p η) (ha : IsSubsequentialScalingLimit ν p a η)
    (hc : ∀ {s : ℕ → ℝ} (r : Realization ν p s η), Kernel.Cubic r)
    (h : Regime l ω (δ / 2) τ) (hb : Admissible b κ δ)
    (hline : Shear.CubeLine (LocalCharacter ha j.frame) δ)
    (hg : Growth (fun t => ‖forecast ν j.support t‖) b (threshold b κ))
    (hs : (profile ν l ω j.polarization).Size ν l ω)
    (hw : ∃ w : PolarizedWindow K j.polarization,
      (profile ν l ω j.polarization).Response ν z w τ) :
    (profile ν l ω j.polarization).Estimate ν z K j τ := by
  refine ⟨⟨l, ω, δ / 2, h, hs, profile_fit j (H := Lp ℝ 2 η.toMeasure) h hb ?_ ?_⟩, hw⟩
  · exact retention ha hη hc hline hb j.support j.character hg
  exact compact_line ha hη hc hline hb.large

/-- End-to-end fixed calibration with real radii, the original two
polarizations and the actual centered noise-integrated affine profile. -/
theorem profile_calibrated
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hη : IsFullScalingLimit ν p η) (ha : IsSubsequentialScalingLimit ν p a η)
    (hu : ∀ᶠ R in atTop, 0 < (L R).1 ∧ 0 < (L R).2)
    (hs : Joint.Strong ν p η z L W) (hr : Joint.Represents W K)
    (hc : ∀ {s : ℕ → ℝ} (r : Realization ν p s η), Kernel.Cubic r)
    (h : Regime l ω (δ / 2) τ) (hb : Admissible b κ δ)
    (hline : ∀ j : Channel, Shear.CubeLine (LocalCharacter ha j.frame) δ)
    (hg : ∀ j : Channel, Growth (fun t => ‖forecast ν j.support t‖) b (threshold b κ))
    (hsize : ∀ j : Channel, (profile ν l ω j.polarization).Size ν l ω)
    (hw : ∀ j : Channel, ∃ w : PolarizedWindow K j.polarization,
      (profile ν l ω j.polarization).Response ν z w τ) :
    ∃ ℓ, Calibrated ν z L K (profile ν l ω) τ ℓ := by
  have he (j : Channel) :=
    profile_estimate j hη ha hc h hb (hline j) (hg j) (hsize j) (hw j)
  simpa only [min_self] using calibrated_of_strong hl hη hu hs hr (profile_covariant ν l ω)
    (he .bond) (he .face)

end StressTensor.Unit
end
