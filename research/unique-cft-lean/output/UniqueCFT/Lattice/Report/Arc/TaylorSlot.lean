module

public import UniqueCFT.Lattice.Report.Arc.TaylorExp
public import UniqueCFT.Lattice.Report.Arc.Resampling

/-! A coefficient with one distinguished linear slot is a genuine
linear form on the direction space. Contracting the slot with a
tensor is independent of the basis used to expand the tensor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Jet

open Null TensorProduct
open scoped TensorProduct Classical

variable {A B E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Base A) (q : A ⊗[ℝ] E) {f : E → ℝ}

theorem analytic_slot (y : E) {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun u => fderiv ℝ f u y) x :=
  ((ContinuousLinearMap.apply ℝ ℝ y).analyticAt _).comp hf.fderiv

def slot (n : ℕ) (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    E →ₗ[ℝ] A where
  toFun y := coeff b q (fun u => fderiv ℝ f u y) n
  map_add' y z := by
    simp only [map_add]
    exact add b q n (analytic_slot y hf) (analytic_slot z hf)
  map_smul' r y := by
    simp only [map_smul,RingHom.id_apply]
    exact scale b q r n (analytic_slot y hf)

theorem slot_apply (n : ℕ) (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (y : E) : slot b q n hf y = coeff b q (fun u => fderiv ℝ f u y) n := rfl

theorem contract (L : E →ₗ[ℝ] B) (v : A →ₗ[ℝ] B) :
    L.liftBaseChange B (v.rTensor E q) =
      ∑ i, v (Module.finBasis ℝ A i) * L (directions q i) := by
  conv_lhs => rw [← reassemble (Module.finBasis ℝ A) q]
  simp only [map_sum,LinearMap.rTensor_tmul,LinearMap.liftBaseChange_tmul,smul_eq_mul,directions]

theorem increment :
    (∑ i, infinitesimal b i ⊗ₜ[ℝ] directions q i) =
      q - (1:A) ⊗ₜ[ℝ] coefficient b.residue.toLinearMap q := by
  have h := congrArg (coefficient b.residue.toLinearMap) (reassemble (Module.finBasis ℝ A) q)
  simp only [map_sum,coefficient_tmul,AlgHom.toLinearMap_apply] at h
  simp only [infinitesimal,directions,sub_tmul,Finset.sum_sub_distrib,reassemble,
    Algebra.algebraMap_eq_smul_one,smul_tmul,← tmul_sum,h]

omit [FiniteDimensional ℝ A] in
theorem project_origin (c : Base B) (π : A →ₐ[ℝ] B) :
    coefficient c.residue.toLinearMap (π.toLinearMap.rTensor E q) =
      coefficient b.residue.toLinearMap q := by
  rw [coefficient_apply,show c.residue.toLinearMap.comp π.toLinearMap =
    b.residue.toLinearMap from LinearMap.ext (residue_project b c π)]

theorem project_increment [FiniteDimensional ℝ B] (c : Base B) (π : A →ₐ[ℝ] B)
    (L : E →ₗ[ℝ] B) :
    (∑ i, π (infinitesimal b i) * L (directions q i)) =
      ∑ i, infinitesimal c i * L (directions (π.toLinearMap.rTensor E q) i) := by
  have h := congrArg (π.toLinearMap.rTensor E) (increment b q)
  rw [map_sub,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one,
    ← project_origin b q c π,← increment c] at h
  have he := congrArg (L.liftBaseChange B) h
  simpa only [map_sum,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,
    LinearMap.liftBaseChange_tmul,smul_eq_mul] using he

end UniqueCFT.Report.Arc.Jet
end
