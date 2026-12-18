module

public import StressTensor.Mirror.Sector
public import StressTensor.Shear.Main

/-!
# Named continuum representatives

Keep the physical exterior vector visible in the conclusion, since
the same representative is used to determine signs and all mixed limits.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open QFTInfra.Foundation MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Space reflectLp reflectLp_twice reflectLp_origin)
open KernelScale (space)
open Shear

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p b μ}
    {x : Space μ} {w : ℝ → Lp ℝ 2 μ.toMeasure} {P : Lp ℝ 2 μ.toMeasure → Prop}

/-- The same direction at all radii and the same coefficient for all
exterior tests of one observation. -/
structure ProfileLine (P : Lp ℝ 2 μ.toMeasure → Prop) (δ : ℝ)
    (w : ℝ → Lp ℝ 2 μ.toMeasure) : Prop where
  bound : ∀ R : ℝ, 0 < R → ((2*R)^3)⁻¹ ≤ ‖w R‖ ∧ ‖w R‖ ≤ (R^3)⁻¹
  estimate : ∀ r : ℝ, 0 < r → ∀ F ∈ space μ (Metric.ball (0 : Point 2) r), P F →
    ∃ c : ℝ, |c| ≤ (2*r)^3 * ‖F‖ ∧
      ∀ R : ℝ, 2*r ≤ R → ‖cube R F - c • w R‖ ≤ (2*r/R)^(3+δ) * ‖F‖

theorem ProfileLine.line (h : ProfileLine P δ w) : CubeLine P δ :=
  ⟨w, h.bound, h.estimate⟩

theorem ProfileLine.positive (h : ProfileLine P δ w) {R : ℝ} (hr : 0 < R) :
    0 < ‖w R‖ := lt_of_lt_of_le (by positivity) (h.bound R hr).1

def Frame.normal : Frame → Point 2
  | .axis => 0
  | .tilted => tilt

theorem LocalCharacter.reflected {k : Frame} {F : Lp ℝ 2 μ.toMeasure}
    (h : LocalCharacter hμ k F) : LocalSector hμ (reflectLp hμ k.normal F) := by
  cases k with
  | axis => rw [Frame.normal, reflectLp_origin]; exact h
  | tilted => exact LocalDiagonal.tilted h

/-- The same chosen unit eigenmode gives both cube profiles. -/
theorem profile_both (hcf : IsConformalField μ Δ)
    (hsim : Simple hμ hcf.1) (hx : Direction hμ hcf.1 x) (hn : ‖x‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Frame, ProfileLine (LocalCharacter hμ k) δ
      (cubeProfile hμ hcf.1 k.normal x) := by
  obtain ⟨δ, hδ, he⟩ := line_remainder hcf (exclusion hμ hcf) hsim hx hn
  refine ⟨δ, hδ, fun k => ⟨fun _ hr => cubeProfile_bound hμ hcf hx.mode hn _ hr, ?_⟩⟩
  intro r hr F hf hF
  let y := k.normal
  have hr' := mul_pos zero_lt_two hr
  have hin := ball_inside hf
  have hg := UniqueCFT.Radial.reflectLp_inside hμ y hin
  let c := coefficient hcf.1 x (2*r) (reflectLp hμ y F)
  refine ⟨c, (coefficient_le hcf.1 hn hr' _).trans_eq (by rw [LinearIsometry.norm_map]), ?_⟩
  intro R hR
  have h₁ := he _ _ hr' hR _ hg hF.reflected
  have h₂ := cube_norm_le R (reflectLp hμ y
    (predict R (reflectLp hμ y F) - c • profile hcf.1 x R))
  rw [LinearIsometry.norm_map, predict_reflect hμ hcf y (hr'.trans_le hR)
    (inside_mono hR hin)] at h₁
  rw [LinearIsometry.norm_map] at h₂
  rw [map_sub, predict_reflect hμ hcf y (hr'.trans_le hR) (inside_mono hR hin),
    reflectLp_twice, map_smul, map_sub, map_smul, cube_predict] at h₂
  exact h₂.trans h₁

end StressTensor.Mirror
end
