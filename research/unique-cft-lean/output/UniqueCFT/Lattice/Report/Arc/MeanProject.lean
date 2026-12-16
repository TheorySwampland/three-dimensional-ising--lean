module

public import UniqueCFT.Lattice.Report.Arc.StationaryRows
public import UniqueCFT.Lattice.Report.Arc.ProjectLimit

/-! Projection of the coefficient algebra commutes with the mean.
The uniqueness test is used on the higher ring, with no requirement
that the homomorphism be surjective. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial TensorProduct
open scoped TensorProduct Classical

variable {A B Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {L : Local A Y →ₗ[A] A} {ℓ : Local B Y →ₗ[B] B}
    {S : Module.End A (Local A Y)} {R : Module.End B (Local B Y)}

theorem mean_project [FiniteDimensional ℝ B] (π : A →ₐ[ℝ] B)
    (hL : MeanContinuous L) (hL₁ : L (unit A Y) = 1) (hLS : ∀ F, L (S F) = L F)
    (hℓ : MeanContinuous ℓ) (hℓ₁ : ℓ (unit B Y) = 1) (hℓR : ∀ J, ℓ (R J) = ℓ J)
    (hu : UniqueStationary S)
    (hp : ∀ F, π.toLinearMap.rTensor _ (S F) = R (π.toLinearMap.rTensor _ F))
    (F : Local A Y) : π (L F) = ℓ (π.toLinearMap.rTensor _ F) := by
  apply (Module.finBasis ℝ B).ext_elem
  intro j
  let l := (Module.finBasis ℝ B).coord j
  let M := l.comp (π.toLinearMap.comp (L.restrictScalars ℝ)) -
    l.comp ((ℓ.restrictScalars ℝ).comp (π.toLinearMap.rTensor _))
  have he (X : Local A Y) : M X = l (π (L X)) - l (ℓ (π.toLinearMap.rTensor _ X)) := rfl
  have hm : ScalarContinuous M := by
    let _ := localTopology Y
    intro c
    simp only [he,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply]
    exact (hL c (l.comp π.toLinearMap)).sub (hℓ (π c) l)
  have hs (X) : M (S X) = M X := by rw [he,he,hLS,hp,hℓR]
  have hz (c : A) : M (c ⊗ₜ[ℝ] one Y) = 0 := by
    have hx : L (c ⊗ₜ[ℝ] one Y) = c := by
      rw [tmul_eq_smul_one_tmul,map_smul,show L (1 ⊗ₜ[ℝ] one Y) = 1 from hL₁,smul_eq_mul,mul_one]
    have hy : ℓ (π c ⊗ₜ[ℝ] one Y) = π c := by
      rw [tmul_eq_smul_one_tmul,map_smul,show ℓ (1 ⊗ₜ[ℝ] one Y) = 1 from hℓ₁,smul_eq_mul,mul_one]
    rw [he,hx,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,hy,sub_self]
  exact sub_eq_zero.mp (LinearMap.congr_fun (hu M hm hs hz) F)

variable [Fintype Y] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {b : Base A} {c : Base B} {n : ℕ}
    {T : Reading b n Y} {φ ψ : Y → Y}

theorem Posterior.Solved.project_mean (h : Posterior.Solved w a q T)
    (π : A →ₐ[ℝ] B) (hL : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ L)
    (hℓ : StationaryLaw c w a (π.toLinearMap.rTensor _ q)
      (Posterior.reverse w a (π.toLinearMap.rTensor _ q) (T.project c π)) φ ψ ℓ)
    (hu : UniqueStationary (Posterior.reverse w a q T))
    (F : Local A Y) : π (L F) = ℓ (π.toLinearMap.rTensor _ F) :=
  mean_project π hL.meanContinuous hL.unit hL.invariant hℓ.meanContinuous hℓ.unit hℓ.invariant
    hu (h.project_reverse c π) F

end UniqueCFT.Report.Arc
end
