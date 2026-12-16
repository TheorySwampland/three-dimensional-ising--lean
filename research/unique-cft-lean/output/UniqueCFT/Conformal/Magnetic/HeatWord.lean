module

public import UniqueCFT.Conformal.Domain.TraceFrame
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplace
import Mathlib.MeasureTheory.Group.Integral

/-! Spatial translations of ordered Euclidean words act on their
Minkowski Fourier representatives by the same phase. Neither time
ordering nor the cumulative-energy cone changes under this motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory OSReconstruction QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ)

variable {m : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

def spatialWord (y : Place) (v : OrderedTest m) : OrderedTest m where
  f i := GNS.shift (join 0 y) (v.f i)
  compact i := (v.compact i).comp_homeomorph (Homeomorph.subRight (join 0 y))
  positive i x hx := by
    simpa only [Pi.sub_apply, join_zero, sub_zero] using
      v.positive i _ ((shift_support _ _ _).mp hx)
  ordered i j hij x hx z hz := by
    simpa only [Pi.sub_apply, join_zero, sub_zero] using
      v.ordered i j hij _ ((shift_support _ _ _).mp hx) _ ((shift_support _ _ _).mp hz)

def spatialPhase (y : Place) (ξ : Point 2) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 2, (y j : ℂ) * (ξ j.succ : ℂ))

theorem pointLaplace_spatial (y : Place) (f : RealTest) (ξ : Point 2) :
    pointLaplace (GNS.shift (join 0 y) f) ξ = spatialPhase y ξ * pointLaplace f ξ := by
  unfold pointLaplace
  rw [← integral_const_mul, ← integral_sub_right_eq_self
    (fun x : Point 2 => spatialPhase y ξ * (pointWave x ξ * (f x : ℂ))) (join 0 y)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change pointWave x ξ * (f (x - join 0 y) : ℂ) = _
  dsimp only
  rw [← mul_assoc]
  apply congrArg (· * _)
  simp only [pointWave, Pi.sub_apply, join_zero, sub_zero, join_succ, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib, spatialPhase]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem spatial_phase_tensor (y : Place) (ψ : Test 2 m) (ξ : Config 2 m) :
    physics (SchwartzMap.compSubConstCLM ℂ (fun _ => join 0 y) ψ) ξ =
      (∏ i, spatialPhase y (ξ i)) * physics ψ ξ := by
  let z : Config 2 m := fun _ => join 0 y
  let A := flattenCLEquivReal m 3
  have he : OSReconstruction.flattenSchwartzNPoint (d := 2)
      (SchwartzMap.compSubConstCLM ℂ z ψ) =
      SCV.translateSchwartz (-(A z)) (OSReconstruction.flattenSchwartzNPoint ψ) := by
    apply SchwartzMap.ext
    intro x
    rw [OSReconstruction.flattenSchwartzNPoint_apply, SchwartzMap.compSubConstCLM_apply,
      SCV.translateSchwartz_apply, OSReconstruction.flattenSchwartzNPoint_apply]
    change ψ (A.symm x - z) = ψ (A.symm (x + -(A z)))
    rw [map_add, map_neg, ContinuousLinearEquiv.symm_apply_apply, sub_eq_add_neg]
  rw [physics_apply, he, section43_physicsFourierFlatCLM_translateSchwartz_apply, physics_apply]
  apply congrArg (· * _)
  simp only [spatialPhase, ← Complex.exp_sum]
  apply congrArg Complex.exp
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [A, Pi.neg_apply, flattenCLEquivReal_apply, Equiv.symm_apply_apply, z]
  simp [Fin.sum_univ_succ, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

theorem Matches.spatial {v : OrderedTest m} {ψ : Test 2 m}
    (hv : Matches (orderedSource v) ψ) (y : Place) :
    Matches (orderedSource (spatialWord y v))
      (SchwartzMap.compSubConstCLM ℂ (fun _ => join 0 y) ψ) := by
  refine matches_of_physics fun ξ hξ => ?_
  rw [spatial_phase_tensor, ← hv.wordLaplace_eq hξ, laplace_word _ hξ]
  simp only [wordLaplace, spatialWord, pointLaplace_spatial, Finset.prod_mul_distrib]

theorem Pair.spatial_word (h : Pair E R) (y : Place) (v : OrderedTest m) :
    translation R (join 0 y) (h.word v) = h.word (spatialWord y v) := by
  obtain ⟨ψ,hψ⟩ := matches_exists (orderedSource v)
  rw [word, ← h.joint_eq_ket hψ, h.translation_joint, h.joint_eq_ket (hψ.spatial y)]
  rfl

end UniqueCFT.GNS.Spectrum.Wick
end
