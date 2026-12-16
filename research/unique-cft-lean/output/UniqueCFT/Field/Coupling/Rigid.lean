module

public import UniqueCFT.Field.Coupling.Local
public import NonzeroQFT.EuclideanPullback
public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-!
# Rigid motions of field samples and local information

The spatial map is x ↦ Q x + v. A field is pushed forward by evaluating
it on tests precomposed with that map. A measurement in U therefore
reads the original field in the inverse image of U.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv rotationRealTestCLM)

/-- A rigid Euclidean change of coordinates, possibly reversing orientation. -/
structure Rigid where
  Q : Matrix (Fin 3) (Fin 3) ℝ
  orthogonal : Q.transpose * Q = 1
  shift : Point 2

namespace Rigid

variable (r : Rigid)

def motion : Point 2 ≃ₜ Point 2 :=
  (rotationPointEquiv r.Q r.orthogonal).toHomeomorph.trans (Homeomorph.addRight r.shift)

theorem motion_apply (x : Point 2) : r.motion x = r.Q.mulVec x + r.shift := rfl

theorem motion_uniform : UniformContinuous r.motion :=
  (rotationPointEquiv r.Q r.orthogonal).toContinuousLinearMap.uniformContinuous.add uniformContinuous_const

theorem motion_symm_uniform : UniformContinuous r.motion.symm :=
  (rotationPointEquiv r.Q r.orthogonal).symm.toContinuousLinearMap.uniformContinuous.comp
    (uniformContinuous_id.add uniformContinuous_const)

def pull : RealTest →L[ℝ] RealTest :=
  (rotationRealTestCLM r.Q r.orthogonal).comp (SchwartzMap.compSubConstCLM ℝ (-r.shift))

theorem pull_apply (f : RealTest) (x : Point 2) : r.pull f x = f (r.motion x) := by
  change f (r.Q.mulVec x - -r.shift) = _
  rw [sub_neg_eq_add, motion_apply]

def push : RealTest →L[ℝ] RealTest :=
  (SchwartzMap.compSubConstCLM ℝ r.shift).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rotationPointEquiv r.Q r.orthogonal).symm)

theorem push_apply (f : RealTest) (x : Point 2) : r.push f x = f (r.motion.symm x) := by
  change f ((rotationPointEquiv r.Q r.orthogonal).symm (x - r.shift)) = _
  rw [sub_eq_add_neg]
  rfl

theorem pull_push (f : RealTest) : r.pull (r.push f) = f :=
  SchwartzMap.ext fun x => by rw [pull_apply, push_apply, Homeomorph.symm_apply_apply]

theorem push_pull (f : RealTest) : r.push (r.pull f) = f :=
  SchwartzMap.ext fun x => by rw [push_apply, pull_apply, Homeomorph.apply_symm_apply]

/-- Field samples transformed in the same direction as their spatial
positions. The inverse is defined on the whole strong dual. -/
def sample : TemperedField ≃ᵐ TemperedField where
  toFun := ContinuousLinearMap.precomp ℝ r.pull
  invFun := ContinuousLinearMap.precomp ℝ r.push
  left_inv ω := by
    ext f
    exact congrArg ω (r.pull_push f)
  right_inv ω := by
    ext f
    exact congrArg ω (r.push_pull f)
  measurable_toFun := (ContinuousLinearMap.precomp ℝ r.pull :
    TemperedField →L[ℝ] TemperedField).continuous.measurable
  measurable_invFun := (ContinuousLinearMap.precomp ℝ r.push :
    TemperedField →L[ℝ] TemperedField).continuous.measurable

theorem sample_apply (ω : TemperedField) (f : RealTest) : r.sample ω f = ω (r.pull f) := rfl

theorem sample_symm_apply (ω : TemperedField) (f : RealTest) :
    r.sample.symm ω f = ω (r.push f) := rfl

theorem pull_compact {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(r.pull f) := by
  rw [show ⇑(r.pull f) = ⇑f ∘ ⇑r.motion from funext (r.pull_apply f)]
  exact hf.comp_homeomorph _

private theorem local_of_motion (e : Point 2 ≃ₜ Point 2)
    (L : RealTest →L[ℝ] RealTest) (h : ∀ f x, L f x = f (e x)) (U : Set (Point 2)) :
    Measurable[localField (e ⁻¹' U), localField U]
      (ContinuousLinearMap.precomp ℝ L : TemperedField →L[ℝ] TemperedField) := by
  let _ : MeasurableSpace TemperedField := localField (e ⁻¹' U)
  refine measurable_localField fun f hf hU => ?_
  have he : ⇑(L f) = ⇑f ∘ ⇑e := funext (h f)
  have hh : HasCompactSupport ⇑(L f) := by rw [he]; exact hf.comp_homeomorph e
  refine measurable_eval (f := L f) hh ?_
  rw [he, tsupport_comp_eq_preimage]
  exact Set.preimage_mono hU

theorem sample_local (U : Set (Point 2)) :
    Measurable[localField (r.motion ⁻¹' U), localField U] r.sample :=
  local_of_motion r.motion r.pull r.pull_apply U

theorem sample_symm_local (U : Set (Point 2)) :
    Measurable[localField (r.motion.symm ⁻¹' U), localField U] r.sample.symm :=
  local_of_motion r.motion.symm r.push r.push_apply U

end Rigid
end UniqueCFT.Coupling

end
