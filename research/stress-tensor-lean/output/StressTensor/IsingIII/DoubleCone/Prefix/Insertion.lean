module

public import StressTensor.IsingIII.DoubleCone.Prefix.Window
public import StressTensor.IsingIII.DoubleCone.Implementation

/-! Mixed real-time boundary values with a fixed magnetic bra.
The first test is transported before the closure of the tensor sum. -/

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

theorem entry_pair (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (hY : Y ∈ patch l) (u : Window.Test cone) (v : Index) (hf : ∀ i, Window.Local cone (f i)) :
    ⟪vector hσ Y, D.stress M v.1 v.2 (complexify u.val) (GNS.vector R (List.ofFn f))⟫_ℂ =
      ∑ w : Index, (pointWeight Δ Y : ℂ) *
        ⟪vector hσ (h ∘ Y), D.stress M w.1 w.2 (complexify (entry u v w).val)
          (GNS.vector R (List.ofFn (magneticPush Δ ∘ f)))⟫_ℂ := by
  obtain ⟨K,hK,hk,hs⟩ := support_box (marked_supported u.property hf)
  let b := (pointWeight Δ Y : ℂ)
  let f' := magneticPush Δ ∘ f
  let G := fun w : Index => stress (n := n) D M (h ∘ Y) w.1 w.2
  let Q := fun w X => b * weight (marked (entry u v w).val f') X
  have hQ (w : Index) (X : Config 2 (n+1)) (hx : X ∉ cube wedge (n+1)) : Q w X = 0 := by
    have hf' : ∀ i, Window.Local wedge (f' i) := fun i => magneticPush_local Δ (hf i)
    have hw := marked_supported (entry u v w).property hf'
    exact mul_eq_zero_of_right _ (weight_zero (fun i => (hw i).2) X hx)
  exact Delay.transport (G := G) (Q := Q) (W := stressFactor Δ b v)
    (stress_bound D M hY.1 v.1 v.2 n) (fun w => stress_bound D M hY.2 w.1 w.2 n)
    (fun w _ hd => stressFactor_smooth Δ b v w hd) (weight_smooth _) hK hk hs hQ
    (fun _ hx => stress_identity D M hℓ hT hY hx v)
    (fun w _ hx => marked_real Δ b u v w hf hx)
    (stress_ray D M hY.1 v.1 v.2 (complexify u.val) f)
    (fun w => ray_mul b (stress_ray D M hY.2 w.1 w.2 (complexify (entry u v w).val) f'))

theorem entry_vector (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (u : Window.Test cone) (v : Index) {s : List RealTest} (hs : FieldIdentity.LocalWord cone s) :
    Vh hσ (D.stress M v.1 v.2 (complexify u.val) (GNS.vector R s)) =
      ∑ w : Index, D.stress M w.1 w.2 (complexify (entry u v w).val)
        (GNS.vector R (s.map (magneticPush Δ))) := by
  refine Vh_eq_of_inner hσ fun l Y hy hh => ?_
  have hf : ∀ i, Window.Local cone (s.get i) := fun i => hs _ (List.get_mem s i)
  have he := entry_pair D M (Y := Y) hℓ hT ⟨hy,hh⟩ u v hf
  simp only [← List.map_ofFn, List.ofFn_get] at he
  rw [inner_sum, Finset.mul_sum]
  exact he.symm

#check @entry_pair
#print axioms entry_pair
#check @entry_vector
#print axioms entry_vector

end StressTensor.IsingIII.DoubleCone.Prefix
end
