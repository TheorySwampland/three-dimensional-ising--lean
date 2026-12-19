module

public import StressTensor.IsingIII.DoubleCone.Local
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry

/-! The special conformal vector field with movable spatial origin.
Its test variation is supported inside the original closed support. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

def field (i : Fin 3) (a : ℝ) (x : Point 2) : Point 2 := Ward.special i (x - a • ex)

def density (i : Fin 3) (a : ℝ) (x : Point 2) : ℝ := 2 * Ward.pairing i (x - a • ex)

theorem field_zero (i : Fin 3) (x : Point 2) :
    field i 0 x = Ward.velocity (Fin.natAdd 7 i) x := by
  rw [field, zero_smul, sub_zero]
  fin_cases i <;> rfl

theorem density_zero (i : Fin 3) (x : Point 2) :
    density i 0 x = Ward.weight (Fin.natAdd 7 i) x := by
  rw [density, zero_smul, sub_zero]
  fin_cases i
  · rfl
  · change 2 * -x 1 = -2 * x 1
    ring
  · change 2 * -x 2 = -2 * x 2
    ring

theorem density_smooth (i : Fin 3) (a : ℝ) : ContDiff ℝ ∞ (density i a) := by
  unfold density Ward.pairing
  by_cases hi : i = 0 <;> simp [hi] <;> fun_prop

theorem field_smooth (i : Fin 3) (a : ℝ) : ContDiff ℝ ∞ (field i a) := by
  change ContDiff ℝ ∞ (fun x => density i a x • (x - a • ex) -
    ((x - a • ex) 0 ^ 2 - (x - a • ex) 1 ^ 2 - (x - a • ex) 2 ^ 2) •
      (Pi.single i 1 : Point 2))
  exact ((density_smooth i a).smul (by fun_prop)).sub (by fun_prop)

def variation (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  (Δ - 3) * density i a x * f x - fderiv ℝ f x (field i a x)

theorem variation_smooth (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) :
    ContDiff ℝ ∞ (variation Δ i a f) :=
  ((contDiff_const.mul (density_smooth i a)).mul f.smooth').sub
    ((f.smooth'.fderiv_right (m := ∞) (by simp)).clm_apply (field_smooth i a))

theorem fderiv_zero (hx : x ∉ tsupport ⇑f) : fderiv ℝ f x = 0 := by
  have hh := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [hh.fderiv_eq]
  exact fderiv_const_apply 0

theorem variation_zero (Δ : ℝ) (i : Fin 3) (a : ℝ) (hx : x ∉ tsupport ⇑f) :
    variation Δ i a f x = 0 := by
  rw [variation, image_eq_zero_of_notMem_tsupport hx, fderiv_zero hx, mul_zero,
    zero_apply, sub_zero]

theorem variation_support (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) :
    tsupport (variation Δ i a f) ⊆ tsupport ⇑f := by
  apply closure_minimal _ (isClosed_tsupport _)
  exact fun _ hx => by_contra fun hn => hx (variation_zero Δ i a hn)

def tangent (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) : RealTest :=
  (show HasCompactSupport (variation Δ i a f) from
    hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (variation_support Δ i a f)).toSchwartzMap
      (variation_smooth Δ i a f)

theorem tangent_apply (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (x : Point 2) : tangent Δ i a f hf x = variation Δ i a f x := rfl

theorem tangent_local (Δ : ℝ) (i : Fin 3) (a : ℝ) (hf : Window.Local O f) :
    Window.Local O (tangent Δ i a f hf.1) :=
  ⟨hf.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (variation_support Δ i a f),
    (variation_support Δ i a f).trans hf.2⟩

#check @field_zero
#print axioms field_zero
#check @density_zero
#print axioms density_zero
#check @density_smooth
#print axioms density_smooth
#check @field_smooth
#print axioms field_smooth
#check @variation_smooth
#print axioms variation_smooth
#check @fderiv_zero
#print axioms fderiv_zero
#check @variation_zero
#print axioms variation_zero
#check @variation_support
#print axioms variation_support
#check @tangent_apply
#print axioms tangent_apply
#check @tangent_local
#print axioms tangent_local

end StressTensor.IsingIII.DoubleCone.Special
end
