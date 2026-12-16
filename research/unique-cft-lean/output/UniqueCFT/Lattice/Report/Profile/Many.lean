module

public import UniqueCFT.Lattice.Report.Arc.Far.ProfileSample
public import UniqueCFT.Analysis.Rigidity.Profile.ManyCoupling
public import UniqueCFT.Analysis.Rigidity.Profile.ManyContinuous

/-! A finite collection of labelled lattice readings with one
multilinear test slot per label and an arbitrary output readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open scoped Classical

variable {ι : Type*} {V : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]
    (L : Local B Y →ₗ[B] Mark B H) (D : Mark B H →ₗ[ℝ] Z)
    (J : ∀ i, V i →ₗ[ℝ] Local B Y) (x : Grid (ι × Fin 3))

def manyEval (y : Site → Y) : (Π i, V i) →ₘₗ[ℝ] B :=
  (MultilinearMap.mkPiAlgebra ℝ ι B).compLinearMap fun i =>
    (eval y).restrictScalars ℝ ∘ₗ (shiftA B Y (placeGrid x i)).restrictScalars ℝ ∘ₗ J i

variable [FiniteDimensional ℝ B]

def manyInput : (Π i, V i) →ₘₗ[ℝ] Local B Y where
  toFun v := Far.bundle fun i => shiftA B Y (placeGrid x i) (J i (v i))
  map_update_add' := by
    intro _ v i a b
    apply eval_ext
    intro y
    simp only [map_add,Far.eval_bundle]
    exact (manyEval J x y).map_update_add v i a b
  map_update_smul' := by
    intro _ v i r a
    apply eval_ext
    intro y
    simp only [LinearMap.map_smul_of_tower,Far.eval_bundle]
    exact (manyEval J x y).map_update_smul v i r a

variable [∀ i, FiniteDimensional ℝ (V i)]

def many : ContinuousMultilinearMap ℝ V Z :=
  asContinuous ((D ∘ₗ L.restrictScalars ℝ).compMultilinearMap (manyInput J x))

theorem many_apply (v : ∀ i, V i) :
    many L D J x v = D (L (Far.bundle (fun i => shiftA B Y (placeGrid x i) (J i (v i))))) := rfl

theorem many_sample (v : ∀ i, V i) (l : Z →ₗ[ℝ] ℝ) :
    l (many L D J x v) = Far.profileSample L (l.comp D) (fun i => J i (v i)) x := rfl

end UniqueCFT.Report.Profile
end
