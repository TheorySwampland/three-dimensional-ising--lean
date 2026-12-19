module

public import StressTensor.IsingIII.RadialSpin.Odd.Visibility
public import StressTensor.IsingIII.RadialSpin.Odd.Component.Proper
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Main
import StressTensor.IsingIII.RadialSpin.Odd.Half.Main

/-! A spin-odd spin-two primary at energy three vanishes. The main
statement only uses proper rotations. Under either reflection law a
conserved mode at the same energy is automatically primary as well. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    (W : Tensor →ₗ[ℝ] Space (Probe.law η p))

/-- No mirror character or conservation assumption is needed. -/
theorem spin_two_zero (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (ho : ∀ A, spin ((Probe.full h p).isSubsequentialScalingLimit ha) (W A) = -W A)
    (hp : ∀ A, UniqueCFT.Radial.Primary ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) 3 (W A))
    (hr : ∀ i j : Fin 3, i < j → ∀ t A, W (transform (Primary.Frame.rotation i j t) A) =
      turn ((Probe.full h p).isSubsequentialScalingLimit ha) i j t (W A)) :
    W = 0 := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hcf := Probe.conformal h p
  have hJ := proper_conserved hμ hcf hs ht hp hr
  obtain ⟨χ, hχ⟩ := exists_cutoff
  obtain ⟨hn, hv, hu, _⟩ := magnet_facts h p ha
  have hn' : Neutral hμ hcf.1 3 (entries W) (magnet h p) χ :=
    half_neutral hμ hcf hJ (fun i j => ho (Matrix.single i j 1))
      (fun _ _ hij => proper_half hμ hr hij) hu hn hv hχ
  exact entries_zero fun i j => zero_of_neutral h p ha (by norm_num : (0:ℝ) < 3)
    hJ hχ hn' i j (hp (Matrix.single i j 1))

/-- Equivalently, for either spatial parity the primary condition may
be replaced by the energy and the vanishing column divergences. -/
theorem conserved_two_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (ho : ∀ A, spin ((Probe.full h p).isSubsequentialScalingLimit ha) (W A) = -W A)
    (hm : ∀ A, Mode (Probe.scale h p) 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) =
      ε • reflect ((Probe.full h p).isSubsequentialScalingLimit ha) w (W A))
    (hd : ∀ j, (∑ i, descendant ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) 3 (axis i) (W (Matrix.single i j 1))) = 0) :
    W = 0 := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  exact spin_two_zero h p ha W hs ht ho
    (primary_of_conserved hμ (Probe.conformal h p) W hε hs ht hm hr hd)
    (fun _ _ hij => signed_turn hμ W hε hr hij.ne)

end StressTensor.IsingIII.RadialSpin.Odd
