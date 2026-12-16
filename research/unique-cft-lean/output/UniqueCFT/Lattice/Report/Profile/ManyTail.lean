module

public import UniqueCFT.Lattice.Report.Profile.TailMulti
public import UniqueCFT.Lattice.Report.Arc.Far.TailGauge
public import UniqueCFT.Lattice.Report.Arc.Far.ProfileSample

/-! For arbitrary finitely many inner readings, the cost depends
polynomially only on their diameter. A terminal mark carrying a strict
decay exponent then gives the same threshold in operator norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Arc.Far
open scoped Classical TensorProduct

set_option synthInstance.maxSize 4096

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {ι : Type*} [Fintype ι] {ℓ : Local B Y →ₗ[B] B}

theorem bundle_extend (J : Option ι → Local B Y) (y : Grid (ι × Fin 3)) (z : Site) :
    bundle (fun i => shiftA B Y (placeGrid (extendGrid y z) i) (J i)) =
      prod B Y (bundle (fun i => shiftA B Y (placeGrid y i) (J (some i)))) (shiftA B Y z (J none)) := by
  apply eval_ext
  intro x
  simp only [eval_prod,eval_bundle,Fintype.prod_option,placeGrid_none,placeGrid_some]
  exact mul_comm _ _

variable [DecidableEq ι] [Nontrivial ι]
    {V : Option ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {d : ℝ} {f : Grid (Option ι × Fin 3) → ContinuousMultilinearMap ℝ V Z}

theorem many_tail (hℓ : MeanContinuous ℓ) (π : B →ₗ[ℝ] Z) (J : ∀ i, V i →ₗ[ℝ] Local B Y)
    (hf : ∀ x v, f x v = π (ℓ (bundle (fun i => shiftA B Y (placeGrid x i) (J i (v i))))))
    (ht : ∀ v : V none, ∀ X l, Beyond d (fun z : Site =>
      (l : B →ₗ[ℝ] ℝ) (ℓ (prod B Y X (shiftA B Y z (J none v)))))) :
    Tail (Arc.Separation.profile ι) d (fun y z => f (extendGrid y z)) := by
  refine Tail.multi fun v l => ?_
  let G := fun i => J i (v i)
  have h := tail_family hℓ (fun X => ht (v none) X (l.comp π))
    (profile_rows (fun i => G (some i)))
  simp only [hf,bundle_extend]
  exact h

end UniqueCFT.Report.Profile
end
