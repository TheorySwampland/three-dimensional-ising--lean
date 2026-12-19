module

public import StressTensor.IsingIII.DoubleCone.Affine.Wedge
public import StressTensor.IsingIII.DoubleCone.Transfer.Affiliation
public import StressTensor.IsingIII.StarCore.Interval.Main
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! Transport for arbitrary chronological tips. The affine reduction
uses the same moving magnetic unitary for all tests and both graphs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity
open RealTime (Source)
open RealTime.Schur (SymmetricGraph)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

open RealTime (Index Smooth coordinate)
open RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous openFutureCone)
open QFTInfra.WightmanAxiom (JointField IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (stressLabel doubleCone LocallyAffiliated TensorAffiliation)
variable {O P : Set (Point 2)} {u v : Point 2}

def Transfer.identity (ho : IsOpen O) (hn : O.Nonempty) : Transfer D M O O where
  U := LinearIsometryEquiv.refl ℂ _
  scalar := Equiv.refl _
  tensor := Equiv.refl _
  openSource := ho
  source := hn
  openTarget := ho
  target := hn
  words := by
    intro s hs
    have he : s.map (Window.relabel (Equiv.refl (Window.Test O))) = s := by
      refine (List.map_congr_left (g := id) fun f hf => ?_).trans (List.map_id s)
      exact Window.relabel_apply _ (hs f hf)
    rw [he]
    rfl
  stress := fun _ _ _ => rfl

theorem standard_doubleCone : doubleCone (-Diamond.time) Diamond.time = cone :=
  StarCore.Interval.standard

include hℓ hT

theorem cone_image (hO : StarCore.ConeImage O) : Nonempty (Transfer D M cone O) := by
  induction hO with
  | cone => exact ⟨Transfer.identity D M isOpen_cone ⟨0,zero_mem_cone⟩⟩
  | translate _ b ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (Affine.translation D M S.openTarget S.target b)⟩
  | dilate _ r hr ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (Affine.dilation D M S.openTarget S.target hℓ hT r hr)⟩
  | rotate _ e ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (Affine.rotation D M S.openTarget S.target hℓ hT e)⟩
  | boost _ e t ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (Affine.directional D M S.openTarget S.target hℓ hT e t)⟩
  | lorentz _ L hL ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (Affine.lorentz D M S.openTarget S.target hℓ hT L hL)⟩

theorem interval_transfer (huv : v - u ∈ openFutureCone 2) :
    Nonempty (Transfer D M cone (doubleCone u v)) :=
  cone_image D M hℓ hT (StarCore.ConeImage.interval huv)

theorem interval_right (huv : v - u ∈ openFutureCone 2) :
    Nonempty (Transfer D M (doubleCone u v) wedge) := by
  obtain ⟨S⟩ := interval_transfer D M hℓ hT huv
  exact ⟨S.symm.trans (Vh_transfer D M hℓ hT)⟩

theorem interval_wedge (huv : v - u ∈ openFutureCone 2)
    (L : Tensor) (hL : IsProperOrthochronous L) (b : Point 2) :
    Nonempty (Transfer D M (doubleCone u v) ((fun x => L.mulVec x + b) '' wedge)) := by
  obtain ⟨S⟩ := interval_right D M hℓ hT huv
  exact ⟨S.trans (Affine.movedWedge D M hℓ hT L hL b)⟩

#check @Transfer.identity
#print axioms Transfer.identity
#check @standard_doubleCone
#print axioms standard_doubleCone
#check @cone_image
#print axioms cone_image
#check @interval_transfer
#print axioms interval_transfer
#check @interval_right
#print axioms interval_right
#check @interval_wedge
#print axioms interval_wedge

end StressTensor.IsingIII.DoubleCone
end
