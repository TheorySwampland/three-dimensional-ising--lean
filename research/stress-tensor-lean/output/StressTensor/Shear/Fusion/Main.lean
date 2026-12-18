module

public import StressTensor.Shear.Fusion.Calibration
public import StressTensor.Shear.Detect.Native
public import StressTensor.Joint.Probe

/-! The separated translation Ward measurement detects the fusion
constant before any microscopic stress convergence is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Fusion

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ μ₀ : FieldLaw}
    {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ τ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {D : ShellData μ}
    {hm : Lower.Magnetic μ Δ} {K : MixedKernel}

theorem family_frame (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z D.magnetic) (hm : Lower.Magnetic μ Δ) :
    PairFrame hμ hcf.1 D := by
  have hs : 0 < probeScale μ₀ p := (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).1
  exact magnetic_frame hμ (MagneticFamily.pair_test (D := D) hv h hl hcf.1 hm)
    (inv_ne_zero hs.ne') (hv.law hl hcf.1)

variable {hμ} (P : Native.Response hμ hcf.1) (V : Point 2 → ℝ → Ambient μ)

theorem detected (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) (hm : Lower.Magnetic μ Δ)
    (hr : Lower.Reads (P.data V).stress) :
    P.W Native.face ≠ 0 ∧ Visible hcf.1 (P.data V) :=
  Detect.native hcf P V (MagneticFamily.pair_test (D := P.data V) hv h hl hcf.1 hm)
    (family_frame hμ hcf h hl hv hm) hr

theorem magnetic_fusion (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) (hm : Lower.Magnetic μ Δ)
    (hr : Lower.Reads (P.data V).stress) (hsim : Simple hμ hcf.1) :
    coefficient hcf P V ≠ 0 ∧ ShellFusion (P.data V) Δ (coefficient hcf P V) := by
  obtain ⟨hn,he⟩ := detected hcf P V h hl hv hm hr
  obtain ⟨hc,hf,_⟩ := calibration hcf P V (family_frame hμ hcf h hl hv hm) hn he hsim
  exact ⟨hc,hf⟩

theorem fusion (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) (hm : Lower.Magnetic μ Δ)
    (hr : Lower.Reads (P.data V).stress) (hsim : Simple hμ hcf.1)
    (hc : Coherent (P.data V)) (hK : Represents (P.data V) K) :
    ∃ c : ℝ, c ≠ 0 ∧ Primary.Fusion Δ K c := by
  obtain ⟨hn,hf⟩ := magnetic_fusion hcf P V h hl hv hm hr hsim
  exact ⟨_,hn,hf.fusion hc hK⟩

end StressTensor.Shear.Fusion
end
