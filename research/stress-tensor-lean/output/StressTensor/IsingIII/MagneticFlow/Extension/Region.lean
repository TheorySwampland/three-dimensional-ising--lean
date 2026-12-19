module

public import StressTensor.IsingIII.MagneticFlow.Extension.Local
public import StressTensor.IsingIII.FieldIdentity.Cyclic.Main
public import StressTensor.IsingIII.RealTime.Separate.Geometry

/-! # Compactly localized annihilation on the full joint domain -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress Label stressLabel)
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (Paired)
open scoped SchwartzMap

open StressTensor.IsingIII.RealTime
open QFTInfra.Foundation.Minkowski (Spacelike)

/-- One nonempty physical open region is spacelike to the whole compact
set, with the same choice for all tests and all word lengths. -/
theorem spacelike_open {C : Set (Point 2)} (hC : IsCompact C) :
    ∃ O : Set (Point 2), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ C, ∀ y ∈ O, Spacelike (x-y) := by
  obtain ⟨e,b,hb⟩ := FieldIdentity.wedge_contains hC
  refine ⟨Schur.opposite e b, Schur.open_opposite e b, ?_,
    fun _ hx _ hy => Separate.spacelike_of_wedge (hb hx) hy⟩
  rw [Separate.opposite_eq]
  exact (Geometry.Wedge.Allowed.zero.nonempty.preimage Diamond.nullFrame.surjective).image
    (Schur.motion (-e) b)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {C : Set (Point 2)}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {A A' : Module.End ℂ Y.domain}

/-- Vacuum annihilation determines the joint-domain operator when
commutation is known outside a compact localization region. -/
theorem zero_of_spacelike (h : IsMagneticCFTLimit ν z μ R Δ) (hm : Magnetic Y σ)
    (hC : IsCompact C) (ha : Paired A A') (hv : A Y.vacuum = 0)
    (hc : ∀ f : RealTest, HasCompactSupport ⇑f →
      (∀ x ∈ C, ∀ y ∈ tsupport ⇑f, Spacelike (x-y)) →
      Commute A (Y.act σ (JointField.complexify f))) : A = 0 := by
  obtain ⟨O,ho,hn,hs⟩ := spacelike_open hC
  exact zero_of_vacuum h hm ho hn ha hv fun f hf =>
    hc f hf.1 fun x hx y hy => hs x hx y (hf.2 hy)

end StressTensor.IsingIII.MagneticFlow
