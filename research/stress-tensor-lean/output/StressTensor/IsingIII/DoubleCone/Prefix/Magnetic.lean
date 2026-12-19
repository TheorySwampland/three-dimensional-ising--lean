module

public import StressTensor.IsingIII.DoubleCone.Prefix.Weight
public import StressTensor.IsingIII.DoubleCone.Implementation

/-! Pair the magnetic ray limits against a total family. The same
change of tests works for every length, with no cut remaining. -/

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

include D M in
theorem magnetic_pair (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) (hY : Y ∈ patch l)
    (hf : ∀ i, Window.Local cone (f i)) :
    ⟪vector hσ Y, GNS.vector R (List.ofFn f)⟫_ℂ =
      (pointWeight Δ Y : ℂ) *
        ⟪vector hσ (h ∘ Y), GNS.vector R (List.ofFn (magneticPush Δ ∘ f))⟫_ℂ := by
  obtain ⟨K,hK,hk,hs⟩ := support_box (tests_supported hf)
  let b := (pointWeight Δ Y : ℂ)
  let G := magnetic (n := n) D M (h ∘ Y)
  let Q := fun X => b * weight (tests (magneticPush Δ ∘ f)) X
  let W := fun z : ComplexConfig 2 n => b * power Δ z
  let r := b * ⟪vector hσ (h ∘ Y), GNS.vector R (List.ofFn (magneticPush Δ ∘ f))⟫_ℂ
  have he := Delay.transport (ι := Unit) (G := fun _ => G) (W := fun _ => W)
    (Q := fun _ => Q) (r := fun _ => r)
    (magnetic_bound D M hY.1 n) (fun _ => magnetic_bound D M hY.2 n)
    (fun _ _ hd => contDiffAt_const.mul (power_smooth Δ hd)) (weight_smooth _) hK hk hs
    (fun _ X hx => by
      rw [show Q X = b * weight (tests (magneticPush Δ ∘ f)) X from rfl,
        weight_zero (fun i => (push_supported Δ hf i).2) X hx, mul_zero])
    (fun X hx => by rw [Fintype.sum_unique]; exact magnetic_identity D M hℓ hT hY hx)
    (fun _ X hx => by
      dsimp only [W, Q]
      rw [mul_left_comm, weight_real Δ hf hx, mul_left_comm])
    (magnetic_ray D M hY.1 f) (fun _ => ray_mul b (magnetic_ray D M hY.2 (magneticPush Δ ∘ f)))
  rw [Fintype.sum_unique] at he
  exact he

include D M in
theorem magnetic_words (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) : ActsOnWords Δ (Vh hσ) := by
  intro v hv
  refine Vh_eq_of_inner hσ fun l Y hy hh => ?_
  have hf : ∀ i, Window.Local cone (v.get i) := fun i => hv _ (List.get_mem v i)
  have he := magnetic_pair D M (Y := Y) hℓ hT ⟨hy,hh⟩ hf
  rw [← List.map_ofFn, List.ofFn_get] at he
  exact he.symm

#check @magnetic_pair
#print axioms magnetic_pair
#check @magnetic_words
#print axioms magnetic_words

end StressTensor.IsingIII.DoubleCone.Prefix
end
