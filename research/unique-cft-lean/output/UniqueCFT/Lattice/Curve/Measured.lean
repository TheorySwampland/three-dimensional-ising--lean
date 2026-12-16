module

public import UniqueCFT.Lattice.Curve.MeasuredAverage
public import UniqueCFT.Lattice.Strip.Window.Mixed.Inner

/-! The two measured windows have genuine interior tests. Only the
frontiers of the classical records need curve covers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Filter MeasureTheory Set
open PulseWord.Algebra QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Planar Coupling Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a N : ℕ → ℝ}
    {A L B R : Set ℂ}

theorem measured_lower (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hp : ∀ n, 0 < N n)
    (hoA : IsOpen A) (ha' : Bornology.IsBounded A) (hoL : IsOpen L) (hl : Bornology.IsBounded L)
    (hoB : IsOpen B) (hb : Bornology.IsBounded B) (hoR : IsOpen R) (hr : Bornology.IsBounded R)
    (hcL : CurveCover (frontier L)) (hcR : CurveCover (frontier R))
    (h₁ : Disjoint A L) (h₂ : Disjoint B R)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ R))) :
    FiniteInfo (vacuum globalGerm μ.toMeasure) (D.mixed A L) (D.mixed B R) ∧
    ∀ x < mutualInfo (vacuum globalGerm μ.toMeasure) (D.mixed A L) (D.mixed B R),
      ∀ᶠ n in atTop, x < measuredMean (planeLaw ν) (N n) A L B R := by
  refine MeasuredInner.lower ?_ (norm_vacuum _ _) hN hp
    ⟨hoA.measurableSet,ha'⟩ ⟨hoL.measurableSet,hl⟩
    ⟨hoB.measurableSet,hb⟩ ⟨hoR.measurableSet,hr⟩ h₁ h₂ hd
  intro ω hω hA hB hD
  exact StripWindow.Mixed.inner_of_interior hμ D hA hB hD ω.1 hoL hoR hcL hcR
    (hd.mono subset_closure subset_closure)
    (sampled_interior hN ha hω hoA ha') (sampled_record_interior hN ha hω hoL hl A)
    (sampled_interior hN ha hω hoB hb) (sampled_record_interior hN ha hω hoR hr B)

end UniqueCFT.ContactTransfer
end
