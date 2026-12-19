module

public import StressTensor.IsingIII.DoubleCone.Prefix.Ray
public import StressTensor.IsingIII.DoubleCone.Prefix.Scalar
public import StressTensor.IsingIII.DoubleCone.LocalWord.Basic

/-! Compact product windows and the magnetic Jacobian identity.
A constant from the fixed bra can be carried through each vertical limit. -/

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

def Supported (O : Set (Point 2)) (u : 𝓢(Point 2, ℂ)) : Prop :=
  HasCompactSupport ⇑u ∧ tsupport ⇑u ⊆ O

theorem tests_supported (hf : ∀ i, Window.Local O (f i)) (i : Fin n) :
    Supported O (tests f i) := by
  have he : tsupport ⇑(tests f i) = tsupport ⇑(f i) := by
    unfold tsupport
    congr 1
    ext x
    change ((f i) x : ℂ) ≠ 0 ↔ f i x ≠ 0
    simp
  rw [Supported, HasCompactSupport, he]
  exact hf i

theorem weight_smooth (F : Fin n → 𝓢(Point 2, ℂ)) :
    ContDiff ℝ ∞ (weight F) :=
  contDiff_prod fun i _ => (F i).smooth'.comp (f := fun X : Config 2 n => X i) (by fun_prop)

theorem weight_zero (hf : ∀ i, tsupport ⇑(F i) ⊆ O) (X : Config 2 n) (hx : X ∉ cube O n) :
    weight F X = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, X i ∈ O from hx)
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    ((notMem_tsupport_iff_eventuallyEq.mp (show X i ∉ tsupport ⇑(F i) from
      fun h => hi (hf i h))).eq_of_nhds)

theorem support_box (hf : ∀ i, Supported O (F i)) :
    ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ X ∉ cube K n, weight F X = 0 := by
  exact ⟨⋃ i, tsupport ⇑(F i), isCompact_iUnion (fun i => (hf i).1),
    iUnion_subset fun i => (hf i).2, weight_zero (fun i => subset_iUnion (fun j => tsupport ⇑(F j)) i)⟩

theorem push_supported (Δ : ℝ) (hf : ∀ i, Window.Local cone (f i)) (i : Fin n) :
    Supported wedge (tests (magneticPush Δ ∘ f) i) :=
  tests_supported (f := magneticPush Δ ∘ f) (fun j => magneticPush_local Δ (hf j)) i

theorem weight_real (Δ : ℝ) (hf : ∀ i, Window.Local cone (f i)) (hx : X ∈ cube cone n) :
    weight (tests f) X * power Δ (realPoint ∘ X) =
      (jacobian X : ℂ) * weight (tests (magneticPush Δ ∘ f)) (g ∘ X) := by
  rw [weight_apply, weight_apply, power_real _ hx, jacobian, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := scale_pos (hx i)
  rw [Function.comp_apply, Function.comp_apply, magneticPush_apply Δ (hf i) (hx i),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.rpow_sub hp, Real.rpow_ofNat _ 3]
  congr 1
  field_simp

theorem ray_mul (b : ℂ) {P : Config 2 n → ℂ} {G : ComplexConfig 2 n → ℂ} {w : ℂ}
    (hl : RayLimit P G w) : RayLimit (fun X => b * P X) G (b * w) := by
  intro c hc hm
  have he : rayIntegral c (fun X => b * P X) G = fun e => b * rayIntegral c P G e := by
    funext e
    simp only [rayIntegral, mul_assoc, integral_const_mul]
  rw [he]
  exact (hl c hc hm).const_mul _

#check @tests_supported
#print axioms tests_supported
#check @weight_smooth
#print axioms weight_smooth
#check @weight_zero
#print axioms weight_zero
#check @support_box
#print axioms support_box
#check @push_supported
#print axioms push_supported
#check @weight_real
#print axioms weight_real
#check @ray_mul
#print axioms ray_mul

end StressTensor.IsingIII.DoubleCone.Prefix
end
