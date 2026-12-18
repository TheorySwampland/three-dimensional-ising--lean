module

public import StressTensor.Shear.Matrix.Basic
public import StressTensor.Shear.Cube
import Mathlib.Tactic.Positivity

/-! Locality and uniform essential bounds for the two spherical ends
and the normalized magnetic point in the intervening annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ r R d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {x y u : Space μ}

theorem point_inside (u : Space μ) (z : Point 2) (hr : 0 < r) :
    point hμ hs u z r ∈ localSpace μ (insideAt z r) :=
  Submodule.smul_mem _ _ (place_inside hμ hs z hr (below_inside μ u.property))

theorem outer_outside (y : Space μ) (hR : 0 < R) :
    outer hs y R ∈ localSpace μ (outside R) := by
  have h := move_outside hs (below_outside μ y.property) (-Real.log R)
  rw [neg_neg,Real.exp_log hR,mul_one] at h
  exact Submodule.smul_mem _ _ h

theorem point_continuous (u : Space μ) (r : ℝ) :
    Continuous (fun z => point hμ hs u z r) :=
  (place_continuous hμ hs r u.val).const_smul ((r^Δ)⁻¹)

theorem place_bound (hu : Mode hs d u) (r c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ∀ᵐ ω ∂μ.toMeasure, |(c • place hμ hs z r u.val) ω| ≤ C := by
  obtain ⟨C,hC,h⟩ := mode_bound hμ hs d
  have hw := h _ hu
  unfold Essential at hw
  let F := move hs (-Real.log r) u.val
  have hf : ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ C * ‖u‖ := by
    filter_upwards [move_ae hs (-Real.log r) u.val,
      (sample_preserving hs (-Real.log r)).quasiMeasurePreserving.ae hw] with ω he hω
    unfold F
    rw [he]
    exact hω
  refine ⟨|c| * (C * ‖u‖), by positivity, fun z => ?_⟩
  filter_upwards [Lp.coeFn_smul c (shiftLp hμ z F), shift_ae hμ z F,
    (shift_preserving hμ z).quasiMeasurePreserving.ae hf] with ω he hv hω
  change |(c • shiftLp hμ z F) ω| ≤ _
  rw [he,Pi.smul_apply,hv,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

theorem point_bound (hu : Mode hs Δ u) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ∀ᵐ ω ∂μ.toMeasure, |point hμ hs u z r ω| ≤ C :=
  place_bound hμ hs hu r ((r^Δ)⁻¹)

theorem point_bounded (hu : Mode hs Δ u) (z : Point 2) (r : ℝ) :
    Bounded (point hμ hs u z r) := by
  obtain ⟨C,_,hC⟩ := point_bound hμ hs hu r
  exact ⟨C,hC z⟩

include hμ in
theorem profile_bounded (hx : Mode hs 3 x) (r : ℝ) :
    Bounded (profile hs x r) := by
  obtain ⟨C,_,hC⟩ := place_bound hμ hs hx r ((r^3)⁻¹)
  refine ⟨C,?_⟩
  simpa only [place_apply,shiftLp_zero,profile] using hC 0

include hμ in
theorem outer_bounded (hy : Mode hs 3 y) (R : ℝ) :
    Bounded (outer hs y R) := by
  obtain ⟨C,_,hC⟩ := place_bound hμ hs hy R (R^3)
  refine ⟨C,?_⟩
  simpa only [place_apply,shiftLp_zero,outer] using hC 0

theorem insertion_inside (x u : Space μ) (z : Point 2) (hr : 0 < r) :
    insertion hμ hs x u z r ∈ localSpace μ (insideAt z r) := by
  unfold insertion
  split
  · subst z
    rw [insideAt_zero]
    exact profile_inside hs x hr
  exact point_inside hμ hs u z hr

theorem insertion_bounded (hx : Mode hs 3 x) (hu : Mode hs Δ u) (z : Point 2) (r : ℝ) :
    Bounded (insertion hμ hs x u z r) := by
  unfold insertion
  split
  · exact profile_bounded hμ hs hx r
  exact point_bounded hμ hs hu z r

end StressTensor.Shear.Element
end
