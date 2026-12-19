module

public import StressTensor.IsingIII.WardCharge.Observable.Local.WordAction.Cone
public import StressTensor.IsingIII.WardCharge.Observable.Local.WordAction.Slot
public import StressTensor.IsingIII.StarCore.Main

/-! The same cone and charge work for every slot of a given local
word. Taking the matrix element after the finite sum gives the
prescribed sum of weak derivatives for every common-domain vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Λ : Type*} {n : ℕ}
    {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}

/-- Local labels can use either the original or the adjoint affiliated
closure, independently at each occurrence in the word. -/
theorem localSlots_of_labels (hY : Y.IsRegular)
    {M : Set (Point 2) → VonNeumannAlgebra (GNS.space R)}
    {l : Fin n → Λ} (hl : LocalLabels Y M l)
    {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i))
    {p q : Point 2} (hpq : q - p ∈ openFutureCone 2)
    (hs : ∀ i, tsupport ⇑(f i) ⊆ doubleCone p q) :
    ∀ i, StarCore.LocalSlot Y (M (doubleCone p q)) (l i, JointField.complexify (f i)) := by
  let w := List.ofFn fun i => (l i, JointField.complexify (f i))
  have hw : JointField.IsLocalWord (doubleCone p q) w := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    change HasCompactSupport ⇑(JointField.complexify (f i)) ∧
      tsupport ⇑(JointField.complexify (f i)) ⊆ doubleCone p q
    rw [HasCompactSupport, StarCore.magnetic_tsupport]
    exact ⟨hf i,hs i⟩
  have ha : ∀ a ∈ w, Y.AffiliatedOn a.1 (doubleCone p q) (M (doubleCone p q)) ∨
      Y.AffiliatedOn (Y.adjoint a.1) (doubleCone p q) (M (doubleCone p q)) := by
    intro a hmem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
    exact hl i p q hpq
  exact fun i => StarCore.localSlots_of_word hY hw ha _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- Strong action on arbitrary finite local words, with the geometric
weak reading at each slot and the exact sum of all slot derivatives. -/
theorem hasWordAction (h : IsMagneticCFTLimit ν z μ R Δ) (hY : Y.IsRegular)
    (hm : StarCore.Magnetic Y σ) (U : Fin 10 → OneParameterUnitaryGroup (GNS.space R))
    (hu : ∀ k O, IsOpen O → O.Nonempty → LocalOrbits (U k) O)
    (hQ : ∀ k (p q : Point 2), q - p ∈ openFutureCone 2 →
      ∃ Q : Module.End ℂ Y.domain, Paired Q Q ∧ MagneticAction Y σ (doubleCone p q) (U k) Q) :
    HasWordAction Y (Edge.localAlg R) (fun k => (U k).U) := by
  intro n l hl f hf k
  obtain ⟨p,q,hpq,hs⟩ := exists_word_doubleCone f hf
  obtain ⟨Q,hq,ha⟩ := hQ k p q hpq
  have ho := StarCore.doubleCone_core h hpq
  obtain ⟨hop,hne⟩ := (StarCore.ConeImage.interval hpq).open_nonempty
  have hu' := hu k (doubleCone p q) hop hne
  have hslot := localSlots_of_labels hY hl hf hpq hs
  have hd := derivative_sum h hY hm ho hu' hq ha l (fun j => JointField.complexify (f j)) hslot
  refine ⟨_, hd, fun ξ => ?_⟩
  have hi (i : Fin n) := derivative_of_weakSlot h hY hm ho hu' hq ha l f hslot i ξ
  refine ⟨fun i => (hi i).differentiableAt, ?_⟩
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => (hi i).deriv.symm

end StressTensor.IsingIII.WardCharge.Observable.Local
end
