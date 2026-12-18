module

public import StressTensor.Construction.Fixed
public import StressTensor.Extraction.Shape
public import StressTensor.Probe.Main
public import StressTensor.Mirror.Coefficient
public import StressTensor.Shear.Fusion.Main
public import StressTensor.Unit.Remote
public import StressTensor.Unit.Profile

/-! Starting at the response to one unit magnetic window, the two
channel scales, strong convergence of every joint product, fusion,
and a power gain on the transverse remainder are simultaneous. -/

@[expose] public section
noncomputable section
namespace StressTensor.Construction

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ η : FieldLaw} {R : WightmanFamily 2}
    {Δ δ τ l ω : ℝ} {hμ : IsSubsequentialScalingLimit ν p a η}
    {V : Point 2 → ℝ → Ambient η} {D : Joint.ShellData η}
    {L : ℝ → ℝ × ℝ}

/-- The gain here applies to every sequence of genuine lattice
observables of the prescribed character, including variable cutoffs. -/
def Fit (ν : CriticalState) (δ : ℝ) : Prop :=
  ∀ (j : Unit.Channel) (A : Unit.Cell), Tendsto A.radius atTop atTop →
    (∀ᶠ S in atTop, Mirror.Character j.frame (A.value S)) → A.MirrorFit ν j δ

theorem Fit.profile (hf : Fit ν δ) (hr : Unit.Regime l ω δ τ) (j : Unit.Channel) :
    (Affine.profile ν l ω j.polarization).MirrorFit ν j δ :=
  hf j _ (Unit.profile_radius hr _) (Eventually.of_forall (Unit.profile_character j))

/-- The linear coefficients are only used once a signed pair is
fixed. Their exponent must be the same one as in the initial fit. -/
def AfterCalibration (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (D : Joint.ShellData η) (δ : ℝ) : Prop :=
  ∀ {K : MixedKernel} {F : Tensor → Unit.Cell} {u : ℝ} {ℓ : ℝ × ℝ},
    Joint.Represents D K → Unit.CalibratedSigned ν z L K F u ℓ →
    ∀ j : Unit.Channel, Nonempty (Mirror.Scalar ν j δ)

/-- Remove the growth, normalization, detection and fusion inputs at
once. No assumption is made on the sign of either lattice component. -/
theorem transport (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hcf : IsConformalField η Δ)
    (hv : Joint.MagneticFamily ν p η z V) (P : Native.Response hμ hcf.1)
    (ht : P.W 1 = 0) (hr : Lower.Reads (P.data V).stress)
    (hs : Shear.Simple hμ hcf.1) :
    ∃ (L : ℝ → ℝ × ℝ) (c δ : ℝ), c ≠ 0 ∧ 0 < δ ∧
      (∀ᶠ t : ℝ in atTop, (L t).1 ≠ 0 ∧ (L t).2 ≠ 0) ∧
      Joint.Strong ν p η z L (P.data V) ∧
      Joint.ShellFusion (P.data V) Δ c ∧ Fit ν δ ∧
      AfterCalibration ν z L (P.data V) δ := by
  have hm := (Probe.of_full h p hl).2
  have hn := (Shear.Fusion.detected hcf P V h hl hv hm hr).1
  obtain ⟨hc,hfu⟩ := Shear.Fusion.magnetic_fusion hcf P V h hl hv hm hr hs
  obtain ⟨L,hu,h₁,h₂⟩ := Mirror.exists_scales hcf hs hn hl hv hfu hc
  obtain ⟨d,hd,hf,hq⟩ := Mirror.cell_scalar hcf hs hn hl hv hfu hc
  have ha : Joint.StressAt ν p η L (P.data V).stress :=
    Unit.stress_of_representatives ht h₁ h₂
  have hh : Joint.Strong ν p η z L (P.data V) := Joint.strong_of_stress ha hv
  refine ⟨L,_,d,hc,hd,hu,hh,hfu,hf,?_⟩
  intro K F u ℓ hk hsigned j
  exact hq j (j.fixed_lower hsigned hl hh hk (j.native_pair hcf hn hk))

theorem from_shape (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hcf : IsConformalField η Δ)
    (hv : Joint.MagneticFamily ν p η z V) (Q : Native.Shape hμ)
    (hr : Lower.Reads ((Q.point hcf).data V).stress)
    (hs : Shear.Simple hμ hcf.1) :
    ∃ (L : ℝ → ℝ × ℝ) (c δ : ℝ), c ≠ 0 ∧ 0 < δ ∧
      (∀ᶠ t : ℝ in atTop, (L t).1 ≠ 0 ∧ (L t).2 ≠ 0) ∧
      Joint.Strong ν p η z L ((Q.point hcf).data V) ∧
      Joint.ShellFusion ((Q.point hcf).data V) Δ c ∧ Fit ν δ ∧
      AfterCalibration ν z L ((Q.point hcf).data V) δ :=
  transport h hl hcf hv (Q.point hcf) (Q.point_traceless hcf) hr hs

end StressTensor.Construction
end
