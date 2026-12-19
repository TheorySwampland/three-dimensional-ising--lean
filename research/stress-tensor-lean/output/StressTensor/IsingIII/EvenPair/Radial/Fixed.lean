module

public import StressTensor.IsingIII.EvenPair.Radial.Action

/-! Fixed spin-even marginals can be fed to the shell estimate directly.
The retained coefficient lies in the spin-even part of the critical level. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open UniqueCFT.Radial UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ h u : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem evenInput_of_fixed {X : Plane.Place} (f : Window μ X h) (he : spinLp hμ f.val = f.val) :
    evenInput hμ X h f = f := by
  have hf : flipMap hμ X h f = f := Subtype.ext he
  rw [evenInput_apply, hf, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (H : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "ν₀" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full H p) ha
local notation "μ₀" => Probe.law η p

theorem evenCoeff_even (X : Plane.Place) (f : Window μ₀ X h) :
    UniqueCFT.Radial.Even ν₀ (evenCoeff H p ha X h f).val := by
  rw [UniqueCFT.Radial.Even, evenCoeff_apply, map_smul,
    component_spin ν₀ (Probe.conformal H p), pack_spin, evenInput_fixed]

theorem Cutoff.evenMap_fixed_error (D : Cutoff (Probe.scale H p)) (X : Plane.Place)
    (hh : 0 < h) (hu : h ≤ u) (f : Window μ₀ X h) (he : spinLp ν₀ f.val = f.val) :
    ‖centerMap μ₀ X h u f - evenMap H p ha X h (hh.trans_le hu) f‖ ≤
      (h/u)^(2*Δ + D.gap) * ‖f‖ := by
  have hb := ContinuousLinearMap.le_of_opNorm_le _ (D.evenMap_error H p ha X hh hu) f
  rwa [sub_apply, ContinuousLinearMap.comp_apply, evenInput_of_fixed ν₀ f he] at hb

end StressTensor.IsingIII.EvenPair.Radial
end
