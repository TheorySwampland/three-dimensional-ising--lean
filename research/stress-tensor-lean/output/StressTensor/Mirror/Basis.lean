module

public import StressTensor.Mirror.Polarized

/-! Strong shell representatives and a common projection estimate for
the two symmetry sectors, before fixing their signed units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open KernelScale (AtPolarization)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c σ B κ δ : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ}
    {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}
    (hcf : IsConformalField μ Δ) {P : Native.Response hμ hcf.1}
    (hsim : Shear.Simple hμ hcf.1) (hn : P.W Native.face ≠ 0)

theorem sign_of_ne_zero (hc : c ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * c := by
  rcases hc.lt_or_gt with h | h
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact neg_pos.mpr h⟩
  exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩

include hsim hn

theorem parameters :
    ∃ B κ δ : ℝ, Admissible B κ δ ∧
      ∀ k : Frame, ProfileLine (LocalCharacter hμ k) δ (k.vector P) := by
  obtain ⟨d, _, hl, hpar⟩ :=
    calibrated_parameters hcf hsim (P.unit_direction hcf hn) (P.unit_norm hn)
  obtain ⟨B, hb⟩ := (hpar (1/64) (by norm_num) (by norm_num)).exists
  exact ⟨B, 1/64, d, hb, hl⟩

variable (hf : IsFullScalingLimit ν p μ) (hv : Joint.MagneticFamily ν p μ z V)
    (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0)

include hf hv hfu hc

/-- No microscopic nonvanishing, lattice growth, choice of sign, or
rate of approach to the continuum enters this implication. -/
theorem exists_scales :
    ∃ L : ℝ → ℝ × ℝ, (∀ᶠ R : ℝ in atTop, (L R).1 ≠ 0 ∧ (L R).2 ≠ 0) ∧
      AtPolarization ν p μ L Native.axial (fun x ρ => (P.data V).stress x ρ Native.axial) ∧
      AtPolarization ν p μ L Native.face (fun x ρ => (P.data V).stress x ρ Native.face) := by
  obtain ⟨σ, hs, ho⟩ := sign_of_ne_zero hc
  obtain ⟨B, κ, d, hb, hl⟩ := parameters hcf hsim hn
  have hne (k : Frame) := Frame.scale_ne_zero hcf hn hfu ho hv hf hs (hl k) hb
  have hp (k : Frame) : AtPolarization ν p μ (scales P σ) k.matrix
      (fun x ρ => (P.data V).stress x ρ k.matrix) :=
    Frame.polarization hcf hn hfu ho hv hf hs (hl k) hb
  exact ⟨scales P σ, (hne .tilted).and (hne .axis), hp .tilted, hp .axis⟩

/-- The two radius-one templates grow with a common dilation, leaving
a single positive excess exponent for all subsequent local inputs. -/
theorem common_block :
    ∃ B κ δ : ℝ, Admissible B κ δ ∧ ∀ k : Frame,
      CompactLine ν k B (Lp ℝ 2 μ.toMeasure) (leading B) (remainder B δ) ∧
      (∀ᶠ t : ℝ in atTop, 0 < magnitude ν (k.supported 0) t ∧
        threshold B κ * magnitude ν (k.supported 0) t ≤ magnitude ν (k.supported 0) (B*t)) := by
  obtain ⟨σ, hs, ho⟩ := sign_of_ne_zero hc
  obtain ⟨B, κ, d, hb, hl⟩ := parameters hcf hsim hn
  refine ⟨B, κ, d, hb, fun k => ⟨block_line hf hcf.1 (hl k).line hb, ?_⟩⟩
  exact retained hf hcf.1 (hl k).line hb (k.supported 0) (k.character 0)
    (Frame.nearest hcf hn hfu ho hv hf hs (hl k) hb)

end StressTensor.Mirror
end
