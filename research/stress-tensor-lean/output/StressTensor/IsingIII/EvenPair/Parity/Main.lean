module

public import StressTensor.IsingIII.Generation.Parity.Plane
public import StressTensor.IsingIII.EvenPair.Reflection
public import UniqueCFT.Conformal.Radial.ParityInsertion
import Mathlib.Tactic.Linarith

/-! Spin reversal on the physical time-zero records intertwines every
real wave, also at negative time. Averaging both real coordinates of one
bulk vector therefore produces simultaneous even representatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Parity

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII StressTensor.IsingIII.EvenPair
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

/-- The spin involution commutes with every time shift before projection. -/
theorem flip_realWave (t : ℝ) (f : Ambient (Probe.law μ p)) :
    Generation.Parity.flip h (realWave M hμ t f) = realWave M hμ t (spinLp hμ f) := by
  apply (M.identification hμ).injective
  apply Subtype.ext
  rw [Generation.Parity.identification h M hμ, realWave_identification, realWave_identification]
  let A := (Wick.plane (Probe.law μ p)).starProjection
  let S := Coupling.shiftLp hμ ((-t) • Diamond.time)
  change Generation.Parity.pull hμ (A (complexVector (S f))) =
    A (complexVector (S (spinLp hμ f)))
  have he : Generation.Parity.pull hμ (complexVector (S f)) = complexVector (spinLp hμ (S f)) :=
    complexVector_comp (neg_preserving hμ) _
  rw [Generation.Parity.pull_project, he, show spinLp hμ (S f) = S (spinLp hμ f) from
    spinLp_shift hμ _ _]

private theorem wave_parts (t : ℝ) (W : RealTime.Bulk (Probe.law μ p)) :
    wave M hμ t W = realWave M hμ t (Entropy.Kosaki.realPart W) +
      Complex.I • realWave M hμ t (imagPart W) := by
  conv_lhs => rw [← complexVector_parts W, map_add, map_smul]
  rfl

private theorem average {U : Set (Point 2)} {f : Ambient (Probe.law μ p)}
    (hf : f ∈ localSpace (Probe.law μ p) U) :
    ∃ x ∈ localSpace (Probe.law μ p) U, spinLp hμ x = x ∧ ‖x‖ ≤ ‖f‖ ∧
      ∀ t : ℝ, realWave M hμ t x = (2:ℝ)⁻¹ •
        (realWave M hμ t f + Generation.Parity.flip h (realWave M hμ t f)) := by
  refine ⟨(2:ℝ)⁻¹ • (f + spinLp hμ f),
    Submodule.smul_mem _ _ (Submodule.add_mem _ hf (spinLp_local hμ hf)), ?_, ?_, ?_⟩
  · rw [map_smul, map_add, spinLp_twice, add_comm]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      inv_mul_le_iff₀ zero_lt_two, two_mul]
    exact (norm_add_le _ _).trans_eq (by rw [LinearIsometry.norm_map])
  intro t
  rw [map_smul, map_add, flip_realWave]

/-- The same two even local vectors work at all times. The norm bound
in each coordinate is the norm of the original complex reading. -/
theorem exists_even {U : Set (Point 2)} {W : RealTime.Bulk (Probe.law μ p)}
    (hW : W ∈ RealTime.record (Probe.law μ p) U) :
    ∃ x y : Ambient (Probe.law μ p),
      x ∈ localSpace (Probe.law μ p) U ∧ y ∈ localSpace (Probe.law μ p) U ∧
      spinLp hμ x = x ∧ spinLp hμ y = y ∧ ‖x‖ ≤ ‖W‖ ∧ ‖y‖ ≤ ‖W‖ ∧
      ∀ t : ℝ, realWave M hμ t x + Complex.I • realWave M hμ t y =
        (2:ℝ)⁻¹ • (wave M hμ t W + Generation.Parity.flip h (wave M hμ t W)) := by
  obtain ⟨x, hx, ex, bx, ax⟩ := average h M hμ (realPart_mem hW)
  obtain ⟨y, hy, ey, by', ay⟩ := average h M hμ (imagPart_mem hW)
  refine ⟨x, y, hx, hy, ex, ey, bx.trans ?_, by'.trans ?_, ?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Complex.reCLM.coeFn_compLp W] with ω hω
    rw [Entropy.Kosaki.realPart, hω, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Complex.imCLM.coeFn_compLp W] with ω hω
    rw [imagPart, hω, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  intro t
  rw [ax, ay, wave_parts, map_add, map_smul, smul_comm Complex.I ((2:ℝ)⁻¹),
    ← smul_add, smul_add Complex.I, add_add_add_comm]

#check @flip_realWave
#print axioms flip_realWave
#check @exists_even
#print axioms exists_even

end StressTensor.IsingIII.EvenPair.Parity
end
