module

public import StressTensor.Native.Fourier.Physical
public import StressTensor.Native.Scale
public import StressTensor.Shear.Cube

/-! Locality survives the weak extraction of bounded microscopic
windows. Their Euclidean exterior responses are independent of all
choices of weak subsequences and realizations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}

open UniqueCFT.Mixing KernelScale
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {u : ℕ → Mirror.Ambient ν} {C Δ : ℝ} {x : Ambient μ}
    {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {l : Bool → Cylinder.Test V → ℝ}

/-- An eventually local source, allowing arbitrary representatives and
all ties in the lattice cube. -/
def Supported (a : ℕ → ℝ) (u : ℕ → Mirror.Ambient ν) : Prop :=
  ∀ᶠ n in atTop, ∃ F, SpinLocal (Kernel.inner a (fun _ => 0) (1/2) n) F ∧
    u n =ᵐ[ν.val.toMeasure] F

theorem Supported.comp (h : Supported a u) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Supported (a ∘ s) (u ∘ s) := hs.eventually h

theorem Supported.inside (h : Supported a u) (w : Realization ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hw : Kernel.Weak (bulkMap μ) (fun n => Kernel.lift w n (u n)) x) :
    x ∈ localSpace μ (inside 1) := by
  have hl : ∀ᶠ n in atTop, Kernel.lift w n (u n) ∈
      spinSpace (w.measure n) (Kernel.inner a (fun _ => 0) (1/2) n) := by
    filter_upwards [h] with n hn
    obtain ⟨_,hf,hu⟩ := hn
    exact Kernel.lift_mem w n hf hu
  have he : ∀ᶠ n in atTop, ‖Kernel.lift w n (u n)‖ ≤ C :=
    hb.mono fun n hn => ((Kernel.lift w n).norm_map _).trans_le hn
  have hh := Kernel.localization w
    ((Kernel.cubic w hs).inside (o := fun _ => 0) (Kernel.zero_center a) (half_pos one_pos))
    hw he hl
  simpa only [mul_one_div, div_self (two_ne_zero : (2:ℝ) ≠ 0)] using Shear.ball_inside hh

theorem MomentLimit.localized (h : MomentLimit p a u l)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) (hu : Supported a u) :
    ∃ x : Ambient μ, ‖x‖ ≤ C ∧ x ∈ localSpace μ (inside 1) ∧ Represents l x := by
  obtain ⟨s,hS,⟨w⟩⟩ := exists_realization hμ
  have he := hS.tendsto_atTop
  obtain ⟨k,x,hk,hx,hr,hw⟩ := (h.comp he).extract w (he.eventually hb)
  have ht := hk.tendsto_atTop
  exact ⟨x,hx,((hu.comp he).comp ht).inside (w.comp ht) hs (ht.eventually (he.eventually hb)) hw,hr⟩

theorem ZMomentLimit.localized (h : ZMomentLimit z a u l)
    (hlim : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) (hu : Supported a u) :
    ∃ x : Ambient (Probe.law μ p), ‖x‖ ≤ C ∧ x ∈ localSpace (Probe.law μ p) (inside 1) ∧
      Represents (fun b f => l b (scaled (Joint.probeScale μ p)⁻¹ f)) x :=
  (h.change hlim p ha hb).localized
    ((Probe.full hlim p).isSubsequentialScalingLimit ha) (Probe.scale hlim p) hb hu

end StressTensor.Native.Fourier
end
