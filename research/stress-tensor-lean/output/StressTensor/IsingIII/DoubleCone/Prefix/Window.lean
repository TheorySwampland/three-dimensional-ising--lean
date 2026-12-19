module

public import StressTensor.IsingIII.DoubleCone.Prefix.Stress
public import StressTensor.IsingIII.DoubleCone.Prefix.Weight
public import StressTensor.IsingIII.DoubleCone.MatrixTest.Main

/-! Move a single real tensor entry, retaining all nine components of
its image. The volume factor from the first insertion cancels dimension three. -/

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

open MeasureTheory
open Delay (cube RayLimit rayIntegral jacobian)
variable {O : Set (Point 2)} {f : Fin n → RealTest} {F : Fin n → 𝓢(Point 2, ℂ)}
open RealTime (Index)
open ComplexChart (scaleC_real LC_real realMatrix)
variable {U : Config 2 (n+1)}

def entry (u : Window.Test cone) (v w : Index) : Window.Test wedge :=
  Window.weighted forward ((forward_frame w.1 v.1).mul (forward_frame w.2 v.2)) u

theorem entry_image (u : Window.Test cone) (v w : Index) {x : Point 2} (hx : x ∈ cone) :
    (entry u v w).val (g x) = L x w.1 v.1 * L x w.2 v.2 * u.val x :=
  Window.weighted_image forward ((forward_frame w.1 v.1).mul (forward_frame w.2 v.2)) u hx

def marked (u : RealTest) (f : Fin n → RealTest) : Fin (n+1) → 𝓢(Point 2, ℂ) :=
  Fin.cons (complexify u) (tests f)

theorem marked_supported {u : RealTest} (hu : Window.Local O u)
    (hf : ∀ i, Window.Local O (f i)) (i : Fin (n+1)) : Supported O (marked u f i) := by
  have hv : ∀ j : Fin (n+1), Window.Local O ((Fin.cons u f : Fin (n+1) → RealTest) j) := by
    intro j
    cases j using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hu
    | succ j => rw [Fin.cons_succ]; exact hf j
  have he : marked u f = tests (Fin.cons u f) := by
    funext j
    cases j using Fin.cases <;> simp [marked, tests]
  rw [he]
  exact tests_supported hv i

theorem marked_weight (u : RealTest) (f : Fin n → RealTest) (U : Config 2 (n+1)) :
    weight (marked u f) U = (u (U 0) : ℂ) * weight (tests f) (fun i : Fin n => U i.succ) := by
  simp only [RealTime.Word.weight, marked, Fin.prod_univ_succ (n := n),
    Fin.cons_zero, Fin.cons_succ, complexify_apply]

theorem stressFactor_real (Δ : ℝ) (b : ℂ) (v w : Index) (U : Config 2 (n+1)) :
    stressFactor Δ b v w (realPoint ∘ U) = (scale (U 0) : ℂ) ^ 3 *
      (b * power Δ (realPoint ∘ (fun i : Fin n => U i.succ))) *
      ((L (U 0) w.1 v.1 : ℂ) * (L (U 0) w.2 v.2 : ℂ)) := by
  simp only [stressFactor, frame, Function.comp_apply, scaleC_real, LC_real, realMatrix,
    Matrix.of_apply]
  rfl

theorem marked_real (Δ : ℝ) (b : ℂ) (u : Window.Test cone) (v w : Index)
    (hf : ∀ i, Window.Local cone (f i)) (hu : U ∈ cube cone (n+1)) :
    weight (marked u.val f) U * stressFactor Δ b v w (realPoint ∘ U) =
      (jacobian U : ℂ) * (b * weight (marked (entry u v w).val (magneticPush Δ ∘ f)) (g ∘ U)) := by
  let X : Config 2 n := fun i => U i.succ
  have hx : X ∈ cube cone n := fun i => hu i.succ
  have hj : jacobian U = scale (U 0) ^ 3 * jacobian X := Fin.prod_univ_succ _
  rw [marked_weight, marked_weight, stressFactor_real, hj, Complex.ofReal_mul,
    Complex.ofReal_pow, Function.comp_apply, entry_image _ _ _ (hu 0),
    Complex.ofReal_mul, Complex.ofReal_mul]
  change (u.val (U 0) : ℂ) * weight (tests f) X *
    ((scale (U 0) : ℂ) ^ 3 * (b * power Δ (realPoint ∘ X)) * _) =
    _ * (b * (_ * weight (tests (magneticPush Δ ∘ f)) (g ∘ X)))
  calc
    _ = (scale (U 0) : ℂ) ^ 3 * b * ((L (U 0) w.1 v.1 : ℂ) * L (U 0) w.2 v.2) *
        u.val (U 0) * (weight (tests f) X * power Δ (realPoint ∘ X)) := by ring
    _ = _ := by rw [weight_real Δ hf hx]; ring

#check @entry
#print axioms entry
#check @entry_image
#print axioms entry_image
#check @marked_supported
#print axioms marked_supported
#check @marked_weight
#print axioms marked_weight
#check @stressFactor_real
#print axioms stressFactor_real
#check @marked_real
#print axioms marked_real

end StressTensor.IsingIII.DoubleCone.Prefix
end
