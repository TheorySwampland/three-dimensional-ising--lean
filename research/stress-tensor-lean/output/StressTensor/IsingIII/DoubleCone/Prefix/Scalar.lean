module

public import StressTensor.IsingIII.DoubleCone.Prefix.Wick

/-! Conformal factor for the magnetic part of a word on the common
complex branch. Both Wick and real restrictions include the empty word. -/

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

def power (Δ : ℝ) (z : ComplexConfig 2 n) : ℂ := ∏ i, factorC (Δ + 3) (z i)

theorem power_smooth (Δ : ℝ) (hd : z ∈ Delay.positiveDenominator n) :
    ContDiffAt ℂ ∞ (power Δ) z := by
  refine contDiffAt_prod fun i _ => ?_
  exact (ComplexChart.contDiffAt_factorC (Δ + 3) (hd i)).comp z
    (f := fun w : ComplexConfig 2 n => w i) (by fun_prop)

theorem power_wick (Δ : ℝ) (hX : Ordered X) :
    power Δ (wick ∘ X) = (pointWeight Δ X : ℂ) := by
  rw [power, pointWeight, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Function.comp_apply, ComplexChart.factorC_wick _ (time_ne_ex (hX.1 i)),
      add_sub_cancel_right]

theorem power_real (Δ : ℝ) (hX : X ∈ Delay.cube cone n) :
    power Δ (realPoint ∘ X) = ∏ i, ((scale (X i) ^ Δ : ℝ) : ℂ) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ComplexChart.factorC_real _ (d_pos (hX i)), add_sub_cancel_right]

theorem append_weight (Δ : ℝ) (Y : Config 2 l) (X : Config 2 n) :
    pointWeight Δ (Fin.append (negative Y) X) = pointWeight Δ Y * pointWeight Δ X := by
  rw [← negative_weight Y Δ]
  simp only [pointWeight, Fin.prod_univ_add (a := l) (b := n), Fin.append_left,
    Fin.append_right]

theorem append_image (Y : Config 2 l) (X : Config 2 n) :
    h ∘ Fin.append (negative Y) X = Fin.append (negative (h ∘ Y)) (h ∘ X) := by
  rw [negative_h]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

theorem append_distinct (hY : Ordered Y) (hX : Ordered X) :
    Function.Injective (Fin.append (negative Y) X) :=
  fun _ _ he => (append_strict hY hX).injective (congrFun he 0)

theorem append_off_pole (hY : Ordered Y) (hX : Ordered X) :
    ∀ i, Fin.append (negative Y) X i ≠ ex := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [Fin.append_left]
    exact fun he => (negative_lt hY j).ne (congrFun he 0)
  · rw [Fin.append_right]
    exact time_ne_ex (hX.1 j)

theorem magnetic_identity (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) (hY : Y ∈ patch l) (hX : X ∈ patch n) :
    magnetic D M Y (wick ∘ X) = (pointWeight Δ Y : ℂ) * power Δ (wick ∘ X) *
      magnetic D M (h ∘ Y) (Delay.mapPoints (wick ∘ X)) := by
  obtain ⟨J,hJ,hc,_⟩ := hσ.2.2.1.2
  have he := euclidean_magnetic_of_covariant hc (append_distinct hY.1 hX.1)
    (append_off_pole hY.1 hX.1)
  rw [append_image, ← pointWeight, append_weight] at he
  rw [Delay.mapPoints_wick, magnetic_wick D M hℓ hT hY.1 hX.1,
    magnetic_wick D M hℓ hT hY.2 hX.2, power_wick Δ hX.1,
    euclidean_magnetic_eq hσ hT hJ (append_distinct hY.1 hX.1),
    euclidean_magnetic_eq hσ hT hJ (append_distinct hY.2 hX.2), he,
    Complex.ofReal_mul, Complex.ofReal_mul]

#check @power_smooth
#print axioms power_smooth
#check @power_wick
#print axioms power_wick
#check @power_real
#print axioms power_real
#check @append_weight
#print axioms append_weight
#check @append_image
#print axioms append_image
#check @append_distinct
#print axioms append_distinct
#check @append_off_pole
#print axioms append_off_pole
#check @magnetic_identity
#print axioms magnetic_identity

end StressTensor.IsingIII.DoubleCone.Prefix
end
