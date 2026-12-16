module

public import UniqueCFT.Lattice.Report.Profile.Stationary
public import UniqueCFT.Lattice.Report.Profile.Relabel
public import UniqueCFT.Analysis.Rigidity.Profile.Motion

/-! A simultaneous relabeling of all marked points becomes an exact
symmetry of the continuum kernel, even when the chosen representatives
are equivariant only after quotienting by invisible insertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] {E A Y : Type} [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] [AddCommGroup E] [Module A E] {ℓ : Local A Y →ₗ[A] A}
    {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E} {n : ℕ} {x : Config ι}

theorem relabel_many (r : Relabel Y) (X : ι → Local A Y) (z : Grid (ι × Fin 3)) :
    r.reading.baseChange A (Far.bundle (fun i =>
      shiftA A Y (placeGrid (moveAll r.site z) i) (X i))) =
    Far.bundle (fun i => shiftA A Y (placeGrid z i) (r.reading.baseChange A (X i))) := by
  refine eval_ext fun y => ?_
  rw [r.reading_eval,Far.eval_bundle,Far.eval_bundle]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [shiftA_eval,shiftA_eval,r.reading_eval,r.table_shift]
  rfl

variable [DecidableEq ι] [Nontrivial ι] [Module ℝ E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E] [Fintype Y] {b : Base A} {w : Radial.Weight} {a : Y}
    {q : A ⊗[ℝ] Radial.Space Y} {φ ψ : Y → Y} {T : Module.End A (Local A Y)}

local instance (priority := high) motionInputGroup : NormedAddCommGroup E := inducedGroup E
local instance (priority := high) motionInputSpace : NormedSpace ℝ E := inducedSpace E
local instance (priority := high) motionOutputGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := high) motionOutputSpace : NormedSpace ℝ A := inducedSpace A

theorem marked_motion
    (hs : Scheme (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n (separation ι)
      (manyCoupling (fun _ => (C.restrictScalars ℝ).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z))
    (hℓ : StationaryLaw b w a q T φ ψ ℓ) (hq : Resampling.RegularEnergy w a q)
    (r : Relabel Y) (R : Rigidity.Profile.Vector → Rigidity.Profile.Vector)
    (hr : ∀ k z, R (site n k z) = site n k (r.site z))
    (hR : Continuous R) (hi : Function.Injective R)
    (hm : ∀ F, ℓ (r.reading.baseChange A F) = ℓ F)
    (hJ : ∀ u, r.reading.baseChange A (J u) - J u ∈ Resampling.extended b w a q)
    (hx : x ∈ (separation ι).region) :
    markedKernel ι ℓ J C n (moveAll R x) = markedKernel ι ℓ J C n x := by
  let _ := inducedComplete A
  let f := fun z => many (V := fun _ : ι => E) (meanToMark ℓ)
    (markOutput A) (fun _ => J.restrictScalars ℝ) z
  refine congrArg (fun P : ContinuousMultilinearMap ℝ (fun _ : ι => E) A => ⇑P)
    (hs.motion (moveAll r.site) (moveAll R) (moveAll_site _ _ hr)
      (moveAll_continuous hR) hx (moveAll_region hi hx) ?_)
  refine Tested.of_multi (p := id)
    (G := fun _ : ℕ => fun z => f (moveAll r.site z) - f z) ?_
  intro v
  apply Tested.of_dual
  intro l
  have hz : ∀ X ∈ Resampling.extended b w a q, meanToMark ℓ X = 0 := by
    intro X hX
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill X hX,map_zero]
  have hp := Far.profile_congr (F := fun i => r.reading.baseChange A (J (v i)))
    (G := fun i => J (v i)) (MeanContinuous.scalar (ℓ := ℓ) hℓ.continuous) hz hq (fun _ => hJ _)
    (l.comp (markOutput A))
  apply scalar_many
  refine hp.congr fun z => ?_
  simp only [f,sub_apply,map_sub,many_apply,markOutput_apply,Far.profileSample,
    LinearMap.comp_apply,LinearMap.restrictScalars_apply]
  rw [←relabel_many,hm]

end UniqueCFT.Report.Profile
end
