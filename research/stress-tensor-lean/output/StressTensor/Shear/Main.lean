module

public import StressTensor.Shear.CubeLine
public import StressTensor.Unitarity.Main

/-! The unitarity result removes the low-energy exclusion from the
radial and physical shell estimates on every conformal Ising tangent. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {F : Ambient μ} {w : ℝ → Ambient μ}

/-- The double-mirror channel has no level below three. -/
theorem exclusion : Exclusion hμ hcf.1 := by
  intro d hd x hx hm
  by_contra hn
  exact hd.not_ge (Unitarity.sector_mode_bound hμ hcf hm hn hx)

include hcf in
theorem outside_bound (hr : 0 < r) (hb : r ≤ R) (hf : F ∈ localSpace μ (inside r))
    (hξ : LocalSector hμ F) : ‖predict R F‖ ≤ (r/R)^3 * ‖F‖ :=
  predict_decay hcf (exclusion hμ hcf) hr hb hf hξ

include hμ in
theorem prediction_error :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r R : ℝ, 0 < r → r ≤ R →
      ∀ F ∈ localSpace μ (inside r), LocalSector hμ F →
      ‖predict R F - profile hcf.1 (coordinate hcf.1 3 r F) R‖ ≤ (r/R)^(3+δ) * ‖F‖ :=
  predict_remainder hcf (exclusion hμ hcf)

theorem cube_of_reading (hs : Simple hμ hcf.1) (hw : LocalReading hμ w)
    (hd : Detected w) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLine (LocalSector hμ) δ ∧ CubeLine (LocalDiagonal hμ) δ :=
  cube_both hcf (exclusion hμ hcf) hs (hw.exists_direction hcf (exclusion hμ hcf) hd)

end StressTensor.Shear
end
