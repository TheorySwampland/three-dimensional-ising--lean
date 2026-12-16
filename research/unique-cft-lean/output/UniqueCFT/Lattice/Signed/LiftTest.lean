module

public import UniqueCFT.Analysis.Signed.Definition
public import UniqueCFT.Lattice.Signed.LiftRadius

/-!
# First-moment bounds at a finite mesh

The two inner tests and the two outer tests may use different finite
supports. Taking finite unions only occurs on the spin side of the coupling.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Mixing MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite latticeRadius)

/-- A finite spin observable whose physical sites lie in the indicated set. -/
def PhysicalTest (b : ℝ) (U : Set (Point 2)) (F : SpinConfiguration → ℝ) : Prop :=
  ∃ S : Finset Site, (∀ i ∈ S, latticePoint b i ∈ U) ∧ SpinLocal S F

variable {b r R : ℝ} {o : Point 2} {U : Set (Point 2)} {F G : SpinConfiguration → ℝ}

theorem PhysicalTest.merge (hf : PhysicalTest b U F) (hg : PhysicalTest b U G) :
    ∃ S : Finset Site, (∀ i ∈ S, latticePoint b i ∈ U) ∧ SpinLocal S F ∧ SpinLocal S G := by
  obtain ⟨S, hs, lf⟩ := hf
  obtain ⟨T, ht, lg⟩ := hg
  refine ⟨S ∪ T, ?_, lf.mono Finset.subset_union_left, lg.mono Finset.subset_union_right⟩
  exact fun i hi => (Finset.mem_union.mp hi).elim (hs i) (ht i)

theorem support_inner (hb : 0 < b) (hU : ∀ x ∈ U, dist x o ≤ r)
    {S : Finset Site} (hs : ∀ i ∈ S, latticePoint b i ∈ U) :
    ∀ i ∈ S, latticeRadius (i - translationSite b o) ≤ innerRadius b r :=
  fun i hi => inner_site hb (hU _ (hs i hi))

theorem support_outer (hb : 0 < b) (hU : ∀ x ∈ U, R ≤ dist x o)
    {S : Finset Site} (hs : ∀ i ∈ S, latticePoint b i ∈ U) :
    ∀ i ∈ S, outerRadius b R ≤ latticeRadius (i - translationSite b o) :=
  fun i hi => outer_site hb (hU _ (hs i hi))

/-- The estimates required on one mesh. -/
structure Physical (ν : CriticalState) (b : ℝ) (U V : Set (Point 2)) (C D : ℝ) : Prop where
  pair : ∀ {F H}, PhysicalTest b U F → PhysicalTest b V H → Pair ν.val.toMeasure C F H
  det : ∀ {F G H J}, PhysicalTest b U F → PhysicalTest b U G →
    PhysicalTest b V H → PhysicalTest b V J → Minor ν.val.toMeasure D F G H J

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : ℝ} {f g h j : Ω → ℝ}

theorem Pair.mono (ha : Pair P A f h) (hb : A ≤ B) : Pair P B f h :=
  le_trans ha (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (size_nonneg P f)) (size_nonneg P h))

theorem Minor.mono (ha : Minor P A f g h j) (hb : A ≤ B) : Minor P B f g h j :=
  le_trans ha (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (size_nonneg P f))
      (size_nonneg P g)) (size_nonneg P h)) (size_nonneg P j))

end
end UniqueCFT.Signed

end
