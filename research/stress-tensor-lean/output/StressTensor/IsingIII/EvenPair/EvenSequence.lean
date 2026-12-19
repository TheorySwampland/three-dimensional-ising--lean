module

public import StressTensor.IsingIII.EvenPair.Sequence
public import StressTensor.IsingIII.EvenPair.Parity.Main
import Mathlib.Tactic.Choose

/-! Project the two real coordinates of each local reading onto the even
sector. The same two sequences recover the target at every positive time. -/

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

variable {K : CorrelationKernel} {B : ℝ}

set_option maxHeartbeats 800000 in
theorem even_sequence (W : ℕ → RealTime.Bulk η) (V : ℝ → GNS.space R)
    (hV : ∀ t, 0 < t → Generation.Parity.flip H (V t) = V t)
    (hW : ∀ᶠ n in atTop, W n ∈ RealTime.record η
      (regionAt X (inputRadius n) ∪ regionAt Y (inputRadius n)) ∧ ‖W n‖ ≤ B * readingBound K n)
    (hl : ∀ t, 0 < t → Tendsto (fun n => wave M lim₀ t (W n)) atTop (𝓝 (V t))) :
    ∃ x y : ℕ → Ambient η,
      (∀ᶠ n in atTop, x n ∈ JointWindow η X Y (inputRadius n) ∧
        spinLp lim₀ (x n) = x n ∧ ‖x n‖ ≤ B * readingBound K n) ∧
      (∀ᶠ n in atTop, y n ∈ JointWindow η X Y (inputRadius n) ∧
        spinLp lim₀ (y n) = y n ∧ ‖y n‖ ≤ B * readingBound K n) ∧
      ∀ t, 0 < t → Tendsto (fun n => realWave M lim₀ t (x n) +
        Complex.I • realWave M lim₀ t (y n)) atTop (𝓝 (V t)) := by
  let good (n : ℕ) := W n ∈ RealTime.record η
    (regionAt X (inputRadius n) ∪ regionAt Y (inputRadius n))
  have hex : ∀ n, ∃ x y : Ambient η, good n →
      (x ∈ JointWindow η X Y (inputRadius n) ∧ spinLp lim₀ x = x ∧ ‖x‖ ≤ ‖W n‖) ∧
      (y ∈ JointWindow η X Y (inputRadius n) ∧ spinLp lim₀ y = y ∧ ‖y‖ ≤ ‖W n‖) ∧
      ∀ t, realWave M lim₀ t x + Complex.I • realWave M lim₀ t y =
        (2:ℝ)⁻¹ • (wave M lim₀ t (W n) + Generation.Parity.flip H (wave M lim₀ t (W n))) := by
    intro n
    by_cases hw : good n
    · obtain ⟨x,y,hx,hy,ex,ey,bx,by',he⟩ := Parity.exists_even H M lim₀ hw
      exact ⟨x,y,fun _ => ⟨⟨hx,ex,bx⟩,⟨hy,ey,by'⟩,he⟩⟩
    · exact ⟨0,0,fun h => (hw h).elim⟩
  choose x y hs using hex
  refine ⟨x,y,?_,?_,?_⟩
  · filter_upwards [hW] with n hn
    obtain ⟨hx,ex,bx⟩ := (hs n hn.1).1
    exact ⟨hx,ex,bx.trans hn.2⟩
  · filter_upwards [hW] with n hn
    obtain ⟨hy,ey,by'⟩ := (hs n hn.1).2.1
    exact ⟨hy,ey,by'.trans hn.2⟩
  · intro t ht
    have h := hl t ht
    have hc := ((Generation.Parity.flip H).continuous.tendsto (V t)).comp h
    have hm := (h.add hc).const_smul ((2:ℝ)⁻¹)
    rw [hV t ht, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hm
    apply hm.congr'
    filter_upwards [hW] with n hn
    exact ((hs n hn.1).2.2 t).symm

#check @even_sequence
#print axioms even_sequence

end StressTensor.IsingIII.EvenPair
end
