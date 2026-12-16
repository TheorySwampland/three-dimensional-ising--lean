module

public import UniqueCFT.Lattice.Report.Profile.MarkedScheme
public import UniqueCFT.Lattice.Report.Profile.ManyLimit
public import UniqueCFT.Analysis.Rigidity.Profile.Translation

/-! Label permutation and simultaneous translation of all marked
points. Symmetry of the stationary functional is only needed for
translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module A E] {ℓ : Local A Y →ₗ[A] A}
    {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E} {n : ℕ} {x : Config ι}

def permute (ρ : κ ≃ ι) (x : Config ι) : Config κ := fun i => x (ρ i.1,i.2)

theorem permute_region [DecidableEq ι] [Nontrivial ι] [DecidableEq κ] [Nontrivial κ]
    (ρ : κ ≃ ι) (hx : x ∈ (separation ι).region) :
    permute ρ x ∈ (separation κ).region := by
  have hi : (separation ι).val x ≤ (separation κ).val (permute ρ x) :=
    le_separation_iff.mpr fun i j hij =>
      le_separation_iff.mp le_rfl (ρ i) (ρ j) (ρ.injective.ne hij)
  exact lt_of_lt_of_le hx hi

theorem bundle_permute (ρ : κ ≃ ι) (X : ι → Local A Y) :
    Far.bundle (fun i => X (ρ i)) = Far.bundle X := by
  refine eval_ext fun y => ?_
  rw [Far.eval_bundle,Far.eval_bundle]
  exact Fintype.prod_equiv ρ _ _ fun _ => rfl

theorem bundle_shift (t : Site) (X : ι → Local A Y) :
    Far.bundle (fun i => shiftA A Y t (X i)) = shiftA A Y t (Far.bundle X) := by
  refine eval_ext fun y => ?_
  simp only [Far.eval_bundle,shiftA_eval]

theorem ManyLimit.permute (ρ : κ ≃ ι) {K : (ι → E) → A} {K' : (κ → E) → A}
    (h : ManyLimit ℓ J C n x K) (h' : ManyLimit ℓ J C n (permute ρ x) K')
    (v : ι → E) : K' (v ∘ ρ) = K v := by
  refine (h' _).unique ?_
  apply (h v).congr
  exact Filter.Eventually.of_forall fun k => congrArg ℓ
    (bundle_permute ρ (fun i => shiftA A Y (placeGrid (cell n k x) i)
      (J ((C.symm.toLinearMap^k) (v i))))).symm

variable [DecidableEq ι] [Nontrivial ι] [Module ℝ E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]

local instance (priority := high) movedInputGroup : NormedAddCommGroup E := inducedGroup E
local instance (priority := high) movedInputSpace : NormedSpace ℝ E := inducedSpace E
local instance (priority := high) movedOutputGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := high) movedOutputSpace : NormedSpace ℝ A := inducedSpace A

theorem marked_translate
    (hs : Scheme (V := ContinuousMultilinearMap ℝ (fun _ : ι => E) A) n (separation ι)
      (manyCoupling (fun _ => (C.restrictScalars ℝ).toContinuousLinearEquiv)
        (ContinuousLinearEquiv.refl ℝ A))
      (fun z => many (meanToMark ℓ) (markOutput A) (fun _ => J.restrictScalars ℝ) z))
    (hℓ : ∀ i F, ℓ (shiftA A Y i F) = ℓ F) (hx : x ∈ (separation ι).region) (t : Rigidity.Profile.Vector) :
    markedKernel ι ℓ J C n (translate t x) = markedKernel ι ℓ J C n x := by
  let _ := inducedComplete A
  refine congrArg (fun P : ContinuousMultilinearMap ℝ (fun _ : ι => E) A => ⇑P)
    (hs.translate_eq ?_ hx t)
  intro a z
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [many_apply,many_apply,markOutput_apply,markOutput_apply]
  let X i := shiftA A Y (placeGrid z i) (J (v i))
  have he : Far.bundle (fun i => shiftA A Y (placeGrid (translate a z) i) (J (v i))) =
      shiftA A Y a (Far.bundle X) := by
    rw [←bundle_shift]
    apply congrArg Far.bundle
    funext i
    exact (shift_shift a (placeGrid z i) (J (v i))).symm
  exact (congrArg ℓ he).trans (hℓ _ _)

end UniqueCFT.Report.Profile
end
