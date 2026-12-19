module

public import StressTensor.IsingIII.RealTime.Joint.Label
public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Product
public import StressTensor.IsingIII.OPE.Buffered.Tube.Chain.Leg
public import StressTensor.IsingIII.OPE.Buffered.Tube.Block

/-! Ordered Wick kernels with a mixed central word and two magnetic
words. The two outside words become magnetic vectors at the initial
and final cuts of the central word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)
open RealTime.Chain (Between)
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh mesh}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p) {k n m : ℕ}

/-- The actual magnetic or stress operator between two cuts. -/
def physicalLetter (l : RealTime.Label) (q : Point 2) {a b : ℝ}
    (hl : a < q 0) (hr : q 0 < b) : GNS.space R →L[ℂ] GNS.space R :=
  RealTime.Kernel.labelOp D M l (foot q) (sub_pos.mpr hl) (sub_pos.mpr hr)

/-- The matrix element of a prescribed mixed chain is the kernel of the
joined word. Both outside words may be empty. -/
theorem actual_matrix (l : Fin k → RealTime.Label) (X : Config 2 k) (b : Fin (k+1) → ℝ)
    (hb : Between X (Equiv.refl _) b) {Y : Config 2 n} {Z : Config 2 m}
    (hY : StrictMono fun i => Y i 0) (hy : ∀ i, Y i 0 < b 0)
    (hZ : StrictMono fun i => Z i 0) (hz : ∀ i, b (Fin.last k) < Z i 0) :
    RealTime.Kernel.value (fun u => RealTime.Kernel.byLabel D M
      (Fin.append (fun _ : Fin n => none) (Fin.append l (fun _ : Fin m => none)) u))
        (wickRotate (Fin.append Y (Fin.append X Z))) =
      ⟪Magnetic.vector h (Block.past (b 0) Y),
        chainProduct (physicalLetter D M) l X b hb
          (Magnetic.vector h (Block.future (b (Fin.last k)) Z))⟫_ℂ := by
  obtain ⟨c,hc,hc₁⟩ := exists_cuts_before (X := Y) (b 0) hY hy
  obtain ⟨d,hd,hd₀⟩ := exists_cuts_after (X := Z) (b (Fin.last k)) hZ hz
  have hbd := between_join hb hd hd₀.symm
  have he : c (Fin.last n) = cuts_join b d 0 := hc₁.trans (cuts_join_first hd₀.symm).symm
  let L : Fin n → RealTime.Label := fun _ => none
  let P : Fin m → RealTime.Label := fun _ => none
  have hright : Magnetic.vector h (Block.future (b (Fin.last k)) Z) =
      chainProduct (physicalLetter D M) P Z d hd (GNS.vacuum R) :=
    magnetic_after h ha M Z d hd hd₀
  calc
    _ = ⟪GNS.vacuum R, chainProduct (physicalLetter D M) (Fin.append L (Fin.append l P))
          (Fin.append Y (Fin.append X Z)) (cuts_join c (cuts_join b d))
          (between_join hc hbd he) (GNS.vacuum R)⟫_ℂ :=
      RealTime.Kernel.label_wick D M (Fin.append L (Fin.append l P)) _ _ (between_join hc hbd he)
    _ = _ := by
      rw [chainProduct_append (physicalLetter D M) L (Fin.append l P) hc hbd he,
        chainProduct_append (physicalLetter D M) l P hb hd hd₀.symm, hright]
      exact (magnetic_before h ha M Y c hc hc₁ (chainProduct (physicalLetter D M) l X b hb
        (chainProduct (physicalLetter D M) P Z d hd (GNS.vacuum R)))).symm

#check @RealTime.Kernel.label_wick
#check @chainProduct_append
#check @magnetic_before
#check @magnetic_after
#check @physicalLetter
#print axioms physicalLetter
#check @actual_matrix
#print axioms actual_matrix

end StressTensor.IsingIII.OPE.Buffered.Tube
end
