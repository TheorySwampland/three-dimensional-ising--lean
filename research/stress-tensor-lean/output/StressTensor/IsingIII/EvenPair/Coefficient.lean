module

public import StressTensor.IsingIII.EvenPair.EvenSequence
public import StressTensor.IsingIII.EvenPair.Finite.Limit
public import StressTensor.IsingIII.EvenPair.Decay.Main
import Mathlib.Tactic.Abel

/-! A single tuple of coefficients describes the limiting even vector
at all positive heat times. We close the image in the product topology. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open RadialSpin.Odd (insertAt)
open UniqueCFT.Diamond.Domain (HeatField)
open StressTensor.IsingIII.EvenPair.Radial
open StressTensor.IsingIII.EvenPair.Tensor (Comparison)
open RadialSpin.Odd (magnet magnet_facts insert_bounded)
open Exterior (shellMap)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {Δ : ℝ}
    (H : IsMagneticCFTLimit ν z μ R Δ) (M : RealTime.Unit.Model μ R p)
    (ha : IsVanishingMesh a)
    {X Y : Plane.Place} {r u t C : ℝ}

local notation "η" => Probe.law μ p
local notation "lim₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "scale₀" => Probe.scale H p
local notation "conf₀" => Probe.conformal H p
local notation "m₀" => RadialSpin.Odd.magnet H p

theorem combine_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y Z O b c b' c' : E) (a a' d d' : ℝ) :
    (x + Complex.I • y) -
      ((x - (a • Z + b + c + d • O)) + Complex.I • (y - (a' • Z + b' + c' + d' • O))) =
    ((a:ℂ) + Complex.I * (a':ℂ)) • Z + (b + Complex.I • b') +
      (c + Complex.I • c') + ((d:ℂ) + Complex.I * (d':ℂ)) • O := by
  simp only [add_smul, mul_smul, Complex.coe_smul, smul_sub, smul_add]
  abel

theorem close_combination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Submodule ℝ (Space (Probe.law μ p))} [FiniteDimensional ℝ K]
    (Z : ℝ → E) (O : E) (S T : K →ₗ[ℝ] (ℝ → E))
    (U W : (K × K) →ₗ[ℝ] (ℝ → E))
    (hU : ∀ b, U b = S b.1 + Complex.I • S b.2)
    (hW : ∀ b, W b = T b.1 + Complex.I • T b.2)
    (x y : ℝ → ℕ → E) (V : ℝ → E)
    (a : ℕ → ℝ) (b c : ℕ → K) (d : ℕ → ℝ)
    (a' : ℕ → ℝ) (b' c' : ℕ → K) (d' : ℕ → ℝ)
    (hx : ∀ t, 0 < t → Tendsto (fun n => x t n -
      (a n • Z t + S (b n) t + T (c n) t + d n • O)) atTop (𝓝 0))
    (hy : ∀ t, 0 < t → Tendsto (fun n => y t n -
      (a' n • Z t + S (b' n) t + T (c' n) t + d' n • O)) atTop (𝓝 0))
    (hv : ∀ t, 0 < t → Tendsto (fun n => x t n + Complex.I • y t n) atTop (𝓝 (V t))) :
    ∃ (α : ℂ) (β γ : K × K) (δ : ℂ), ∀ t, 0 < t →
      V t = α • Z t + U β t + W γ t + δ • O := by
  refine Finite.coefficients V Z U W O (fun n => (a n : ℂ) + Complex.I * (a' n : ℂ))
    (fun n => (b n,b' n)) (fun n => (c n,c' n)) (fun n => (d n : ℂ) + Complex.I * (d' n : ℂ)) ?_
  intro t ht
  have h := (hv t ht).sub ((hx t ht).add ((hy t ht).const_smul Complex.I))
  rw [smul_zero, add_zero, sub_zero] at h
  refine h.congr fun n => ?_
  rw [hU, hW, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  exact combine_error (x t n) (y t n) (Z t) O (S (b n) t) (T (c n) t)
    (S (b' n) t) (T (c' n) t) (a n) (a' n) (d n) (d' n)

variable {K : CorrelationKernel} {B : ℝ}

set_option maxHeartbeats 260000 in
theorem even_coefficients (hK : RepresentsSeparatedMoments η K) (hxy : X ≠ Y)
    (W : ℕ → RealTime.Bulk η) (V : ℝ → GNS.space R)
    (hV : ∀ t, 0 < t → Generation.Parity.flip H (V t) = V t)
    (hW : ∀ᶠ n in atTop, W n ∈ RealTime.record η
      (regionAt X (inputRadius n) ∪ regionAt Y (inputRadius n)) ∧ ‖W n‖ ≤ B * readingBound K n)
    (hl : ∀ t, 0 < t → Tendsto (fun n => wave M lim₀ t (W n)) atTop (𝓝 (V t))) :
    ∃ (α : ℂ) (β γ : level scale₀ (2*Δ) × level scale₀ (2*Δ)) (δ : ℂ),
      ∀ t : ℝ, 0 < t → V t = α • doubleWave M lim₀ scale₀ m₀ X Y t +
        complexSingle M lim₀ scale₀ X β t + complexSingle M lim₀ scale₀ Y γ t +
        δ • GNS.vacuum R := by
  obtain ⟨x,y,hx,hy,hv⟩ := even_sequence H M ha W V hV hW hl
  obtain ⟨α,β,γ,δ,hr⟩ := real_coefficients H M ha hK hxy x hx
  obtain ⟨α',β',γ',δ',hi⟩ := real_coefficients H M ha hK hxy y hy
  let := finite_level lim₀ scale₀ (2*Δ)
  exact close_combination (E := GNS.space R) (K := level scale₀ (2*Δ))
    (doubleWave M lim₀ scale₀ m₀ X Y) (GNS.vacuum R)
    (singleWave M lim₀ scale₀ X) (singleWave M lim₀ scale₀ Y)
    (complexSingle M lim₀ scale₀ X) (complexSingle M lim₀ scale₀ Y)
    (Decay.complex_eq M lim₀ scale₀ X) (Decay.complex_eq M lim₀ scale₀ Y)
    (fun t n => realWave M lim₀ t (x n)) (fun t n => realWave M lim₀ t (y n))
    V α β γ δ α' β' γ' δ' hr hi hv

#check @combine_error
#print axioms combine_error
#check @close_combination
#print axioms close_combination
#check @even_coefficients
#print axioms even_coefficients

end StressTensor.IsingIII.EvenPair
end
