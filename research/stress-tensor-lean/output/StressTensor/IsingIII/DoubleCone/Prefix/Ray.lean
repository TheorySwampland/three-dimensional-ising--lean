module

public import StressTensor.IsingIII.DoubleCone.Prefix.Product
public import StressTensor.IsingIII.RealTime.Chain.Recognition

/-! Vertical limits in the original magnetic units, including one
arbitrary complex stress component on the left of the real magnetic word. -/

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

open RealTime.Word (weight)
open RealTime.Oscillation (complexify complexify_apply)
open scoped SchwartzMap

def tests (f : Fin n → RealTest) : Fin n → 𝓢(Point 2, ℂ) := fun i => complexify (f i)

theorem weight_apply (f : Fin n → RealTest) (X : Config 2 n) :
    weight (tests f) X = ∏ i, (f i (X i) : ℂ) := by
  simp only [RealTime.Word.weight, tests, complexify_apply]

theorem magnetic_product (f : Fin n → RealTest) :
    RealTime.Word.product (fun _ => RealTime.Chain.magneticMatrix hσ ha M) (tests f) =
      GNS.vector R (List.ofFn f) := by
  induction n with
  | zero =>
    rw [RealTime.Word.product_zero, List.ofFn_zero]
    rfl
  | succ n ih =>
    rw [RealTime.Word.product_succ, List.ofFn_succ]
    change (RealTime.Chain.magneticMatrix hσ ha M).field (complexify (f 0))
      (RealTime.Word.product (fun _ => RealTime.Chain.magneticMatrix hσ ha M)
        (tests (fun u : Fin n => f u.succ))) = _
    rw [ih]
    exact RealTime.Chain.magnetic_word hσ ha M _ _

theorem magnetic_ray (hY : Ordered Y) (f : Fin n → RealTest) :
    Delay.RayLimit (weight (tests f)) (magnetic D M Y)
      ⟪vector hσ Y, GNS.vector R (List.ofFn f)⟫_ℂ := by
  rw [← magnetic_product M f]
  exact ray D M Fin.elim0 Fin.elim0 (magneticOrder n) hY (tests f)

theorem stress_ray (hY : Ordered Y) (i j : Fin 3) (g : 𝓢(Point 2, ℂ)) (f : Fin n → RealTest) :
    Delay.RayLimit (weight (Fin.cons g (tests f))) (stress D M Y i j)
      ⟪vector hσ Y, D.stress M i j g (GNS.vector R (List.ofFn f))⟫_ℂ := by
  have hr := ray D M ![i] ![j] (stressOrder n) hY (Fin.cons g (tests f))
  rw [RealTime.Word.product_succ] at hr
  have he : Fin.tail (fun u => RealTime.Pinch.matrix M D ![i] ![j] (stressOrder n u)) =
      fun _ => RealTime.Chain.magneticMatrix hσ ha M := by
    funext u
    rw [Fin.tail, stressOrder_succ]
    rfl
  rw [he, Fin.tail_cons, magnetic_product M f, Fin.cons_zero, stressOrder_zero] at hr
  exact hr

#check @weight_apply
#print axioms weight_apply
#check @magnetic_product
#print axioms magnetic_product
#check @magnetic_ray
#print axioms magnetic_ray
#check @stress_ray
#print axioms stress_ray

end StressTensor.IsingIII.DoubleCone.Prefix
end
