module

public import StressTensor.IsingIII.DoubleCone.Prefix.Component

/-! The holomorphic change of a single stress followed by a magnetic
word. Each tensor entry is continued with the same scalar branch. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open RealTime (component phase)
open ComplexChart (factorC scaleC LC)
variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)

open Matrix
open RealTime (Index)
open ComplexChart (scaleC_wick phase_component)
variable {U : Config 2 (n+1)}
open ComplexChart (dC contDiffAt_scaleC contDiffAt_LC_entry)
open Delay (mapPoints positiveDenominator)

def stressFactor (Δ : ℝ) (b : ℂ) (v w : Index) (z : ComplexConfig 2 (n+1)) : ℂ :=
  scaleC (z 0) ^ 3 * (b * power Δ (fun i : Fin n => z i.succ)) * frame (z 0) v w

theorem stressFactor_smooth (Δ : ℝ) (b : ℂ) (v w : Index) {Z : ComplexConfig 2 (n+1)}
    (hz : Z ∈ positiveDenominator (n+1)) :
    ContDiffAt ℂ ∞ (stressFactor Δ b v w) Z := by
  have hd : dC (Z 0) ≠ 0 := fun he => (hz 0).ne' (congrArg Complex.re he)
  have h₀ : ContDiffAt ℂ ∞ (fun z : ComplexConfig 2 (n+1) => z 0) Z := by fun_prop
  have ht : ContDiffAt ℂ ∞ (fun z : ComplexConfig 2 (n+1) => fun i : Fin n => z i.succ) Z :=
    contDiffAt_pi.mpr fun i => by fun_prop
  have hs := (power_smooth (z := fun i : Fin n => Z i.succ) Δ (fun i => hz i.succ)).comp Z ht
  exact (((contDiffAt_scaleC hd).comp Z h₀).pow 3 |>.mul (contDiffAt_const.mul hs)).mul
    (((contDiffAt_LC_entry hd w.1 v.1).comp Z h₀).mul
      ((contDiffAt_LC_entry hd w.2 v.2).comp Z h₀))

theorem stressFactor_wick (Δ : ℝ) (Y : Config 2 l) (v w : Index) (hu : Ordered U) :
    stressFactor Δ (pointWeight Δ Y) v w (wick ∘ U) =
      ((euclideanScale (U 0) ^ 3 *
        pointWeight Δ (Fin.append (negative Y) (fun i : Fin n => U i.succ)) : ℝ) : ℂ) *
          frame (wick (U 0)) v w := by
  rw [stressFactor, append_weight, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Function.comp_apply, scaleC_wick]
  exact congrArg (fun w' => (euclideanScale (U 0) : ℂ) ^ 3 *
    ((pointWeight Δ Y : ℂ) * w') * frame (wick (U 0)) v w)
    (power_wick Δ (ordered_tail hu))

theorem stress_identity (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) (hY : Y ∈ patch l)
    (hU : U ∈ patch (n+1)) (v : Index) :
    stress D M Y v.1 v.2 (wick ∘ U) =
      ∑ w : Index, stressFactor Δ (pointWeight Δ Y) v w (wick ∘ U) *
        stress D M (h ∘ Y) w.1 w.2 (mapPoints (wick ∘ U)) := by
  have he := euclidean_one_stress hT (stress_separated hY.1 hU.1)
    (time_ne_ex (hU.1.1 0)) (append_off_pole hY.1 (ordered_tail hU.1)) (component v.1 v.2)
  rw [append_image, ← pointWeight] at he
  rw [stress_wick D M hℓ hT hY.1 hU.1, he, Complex.ofReal_mul, mul_left_comm,
    frame_contract, Finset.mul_sum, Delay.mapPoints_wick]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [stressFactor_wick _ _ _ _ hU.1, stress_wick D M hℓ hT hY.2 hU.2, mul_assoc]
  rfl

#check @stressFactor
#print axioms stressFactor
#check @stressFactor_smooth
#print axioms stressFactor_smooth
#check @stressFactor_wick
#print axioms stressFactor_wick
#check @stress_identity
#print axioms stress_identity

end StressTensor.IsingIII.DoubleCone.Prefix
end
