module

public import StressTensor.Shear.Cube
import Mathlib.Tactic.Positivity

/-! The continuum transfer estimate in the two frames used at lattice
shells. One actual scalar coefficient for every source works at every
outer radius. The lower bound holds for the same predicted direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial KernelScale QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) {x : Space μ} {F : Ambient μ}

/-- Common-line approximation, including a lower bound for the image of
a unit shear direction and estimates for arbitrary input radii. -/
def CubeLine (P : Ambient μ → Prop) (δ : ℝ) : Prop :=
  ∃ w : ℝ → Ambient μ,
    (∀ R : ℝ, 0 < R → ((2*R)^3)⁻¹ ≤ ‖w R‖ ∧ ‖w R‖ ≤ (R^3)⁻¹) ∧
    ∀ r : ℝ, 0 < r → ∀ F ∈ space μ (Metric.ball (0 : Point 2) r), P F →
      ∃ c : ℝ, |c| ≤ (2*r)^3 * ‖F‖ ∧
        ∀ R : ℝ, 2*r ≤ R → ‖cube R F - c • w R‖ ≤ (2*r/R)^(3+δ) * ‖F‖

theorem CubeLine.mono {P T : Ambient μ → Prop} (h : CubeLine P δ)
    (hp : ∀ F, T F → P F) : CubeLine T δ := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨w,hw,fun r hr F hF hT => he _ hr _ hF (hp F hT)⟩

/-- The same exponent suffices in all reflected frames. -/
theorem cube_line (h : Exclusion hμ hcf.1) (hsim : Simple hμ hcf.1)
    (hd : ∃ u, Direction hμ hcf.1 u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Point 2, CubeLine (fun F => LocalSector hμ (reflectLp hμ y F)) δ := by
  obtain ⟨v,hv⟩ := hd
  obtain ⟨u,hu,hn⟩ := hv.unit
  obtain ⟨δ,hδ,he⟩ := line_remainder hcf h hsim hu hn
  refine ⟨δ,hδ,fun y => ⟨cubeProfile hμ hcf.1 y u,
    fun _ hR => cubeProfile_bound hμ hcf hu.mode hn _ hR, ?_⟩⟩
  intro r hr F hf hξ
  have hr' := mul_pos zero_lt_two hr
  have hF := ball_inside hf
  have hg := reflectLp_inside hμ y hF
  let c := coefficient hcf.1 u (2*r) (reflectLp hμ y F)
  refine ⟨c,?_,?_⟩
  · exact (coefficient_le hcf.1 hn hr' _).trans_eq (by rw [LinearIsometry.norm_map])
  intro R hR
  have h₁ := he _ _ hr' hR _ hg hξ
  have h₂ := cube_norm_le R (reflectLp hμ y
    (predict R (reflectLp hμ y F) - c • profile hcf.1 u R))
  rw [LinearIsometry.norm_map,predict_reflect hμ hcf y (hr'.trans_le hR) (inside_mono hR hF)] at h₁
  rw [LinearIsometry.norm_map] at h₂
  rw [map_sub,predict_reflect hμ hcf y (hr'.trans_le hR) (inside_mono hR hF),
    reflectLp_twice,map_smul,map_sub,map_smul,cube_predict] at h₂
  exact h₂.trans h₁

theorem cube_both (h : Exclusion hμ hcf.1) (hsim : Simple hμ hcf.1)
    (hd : ∃ u, Direction hμ hcf.1 u) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLine (LocalSector hμ) δ ∧ CubeLine (LocalDiagonal hμ) δ := by
  obtain ⟨δ,hδ,he⟩ := cube_line hcf h hsim hd
  refine ⟨δ,hδ,(he 0).mono ?_,(he tilt).mono fun _ hF => hF.tilted⟩
  intro F hF
  rw [reflectLp_origin]
  exact hF

end StressTensor.Shear
end
