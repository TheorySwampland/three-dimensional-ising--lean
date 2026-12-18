module

public import StressTensor.Construction.Shell
public import StressTensor.Probe.Detection.Main
public import StressTensor.Probe.Raw.Main
public import StressTensor.Contact.Profile
public import StressTensor.Affine.Limit

/-! Transfer a pair of separated magnetic measurements to the actual
affine observables. Only two compact probes are used. Their signs are
not prescribed and they need no preliminary three-point formula. -/

@[expose] public section
noncomputable section
namespace StressTensor.Construction

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Channel Regime)
open StressTensor.Affine (X WindowComparison CoarseLimit MassBound)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {μ η : FieldLaw} {R : WightmanFamily 2}
    {Δ δ τ l ω β κ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a η}
    {V : Point 2 → ℝ → Ambient η} {D : Joint.ShellData η}
    {L : ℝ → ℝ × ℝ} {j : Channel}

set_option maxHeartbeats 720000 in
theorem observe (h : IsMagneticCFTLimit ν z μ R Δ) (hl : IsFullScalingLimit ν p η)
    (hd : Joint.Strong ν p η z L D) (B : Probe.Detector D.stress j)
    (hr : Regime l ω δ τ)
    (hx : WindowComparison (X ν z B.ρ B.f j.polarization) β κ)
    (hβ : 0 < β) (hκ : 0 < κ) (ht : τ ≤ l * β) (ht' : τ ≤ (1-l)*κ - 4*l)
    (hc : CoarseLimit (X ν z B.ρ B.f j.polarization) ω (Joint.probeScale μ p ^ 2 * B.value)) :
    Nonempty ((Affine.profile ν l ω j.polarization).Witness ν z L j τ) := by
  have hs : Joint.StressAt ν p η L D.stress :=
    fun r x o ho ρ hρ => (hd r x o ho ρ hρ).1
  exact ⟨B.witness hl h hs (Affine.profile ν l ω j.polarization) τ (Affine.window_change hr hx hβ hκ ht ht')
    (Affine.window_limit hr hx hβ hκ ht' hc)⟩

/-- The estimate on the coarse response still concerns only separated
measurements. It carries the square of the magnetic unit for the two
physical spin windows. -/
def Measures (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (p : NormalizationTest) (B : Lower.Insertion η)
    (β κ ω : ℝ) : Prop :=
  ∀ j : Channel, ∀ A : Probe.Detector B j,
    (∀ i x, 0 ≤ A.f i x) → Disjoint (tsupport ⇑(A.f 0)) (tsupport ⇑(A.f 1)) →
    WindowComparison (X ν z A.ρ A.f j.polarization) β κ ∧
    CoarseLimit (X ν z A.ρ A.f j.polarization) ω (Joint.probeScale μ p ^ 2 * A.value)

theorem observations (h : IsMagneticCFTLimit ν z μ R Δ) (hl : IsFullScalingLimit ν p η)
    (hcf : IsConformalField η Δ) (P : Native.Response hμ hcf.1)
    (hd : Joint.Strong ν p η z L (P.data V))
    (hread : Lower.Reads (P.data V).stress)
    (hf : Fit ν δ) (hr : Regime l ω δ τ)
    (hβ : 0 < β) (hκ : 0 < κ) (ht : τ ≤ l * β) (ht' : τ ≤ (1-l)*κ - 4*l)
    (hb : ∀ i : Channel, MassBound ν i.polarization)
    (hm : Measures ν z μ p (P.data V).stress β κ ω) :
    Contact.ProfileData ν z L l ω δ τ := by
  refine ⟨hr,hb,hf.profile hr,fun i => ?_⟩
  obtain ⟨B,_,_,hpos,hsep⟩ := Probe.positive_detector hcf P V (Probe.of_full h p hl).2 hread i
  obtain ⟨hx,hc⟩ := hm i B hpos hsep
  exact observe h hl hd B hr hx hβ hκ ht ht' hc

end StressTensor.Construction
end
