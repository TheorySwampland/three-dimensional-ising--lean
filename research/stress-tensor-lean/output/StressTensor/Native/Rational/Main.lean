module

public import StressTensor.Native.Rational.Dense
public import StressTensor.Native.Rational.Continuity

/-! Extension of mirror equivariance from odd-square integer normals.
The zero normal acts trivially and requires no continuity assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational

open Filter QFTInfra.Foundation UniqueCFT.Coupling UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem householder_origin : householder 0 = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [Matrix.one_mulVec, ← mirror_motion, mirror_origin]

theorem householder_ray (y : Point 2) (n : ℕ) :
    householder (ray y n) = householder (latticePoint 1 (normal y n)) :=
  congrArg Rigid.Q (mirror_normal_smul _ (factor_pos n).ne')

theorem reflectLp_ray (y : Point 2) (n : ℕ) (F : Ambient μ) :
    reflectLp hμ (ray y n) F = reflectLp hμ (latticePoint 1 (normal y n)) F :=
  congrArg (fun r : Rigid => MeasureTheory.Lp.compMeasurePreserving r.sample
    (r.preserving hμ) F) (mirror_normal_smul _ (factor_pos n).ne')

theorem reflect_ray (y : Point 2) (n : ℕ) (F : Space μ) :
    reflect hμ (ray y n) F = reflect hμ (latticePoint 1 (normal y n)) F := by
  apply Subtype.ext
  exact reflectLp_ray hμ y n F.val

theorem extend (W : Tensor →ₗ[ℝ] Space μ)
    (h : ∀ z : Site, Odd (∑ d, (z d)^2) → ∀ A,
      W (transform (householder (latticePoint 1 z)) A) = reflect hμ (latticePoint 1 z) (W A))
    (y : Point 2) (A : Tensor) :
    W (transform (householder y) A) = reflect hμ y (W A) := by
  by_cases hy : y = 0
  · subst y
    rw [householder_origin, transform, one_mul, Matrix.transpose_one, mul_one]
    exact Subtype.ext (reflectLp_origin hμ _).symm
  have ht := ((W.continuous_of_finiteDimensional.continuousAt.comp
    (transform_continuousAt hy A)).tendsto).comp (ray_tendsto y)
  have hr := (reflect_continuousAt hμ hy (W A)).tendsto.comp (ray_tendsto y)
  refine tendsto_nhds_unique_of_eventuallyEq ht hr (.of_forall fun n => ?_)
  change W (transform (householder (ray y n)) A) = reflect hμ (ray y n) (W A)
  rw [householder_ray, reflect_ray, h _ (odd_normal y n)]

theorem W_mirror (E : ExteriorForm μ)
    (h : ∀ z : Site, Odd (∑ d, (z d)^2) → ∀ A,
      E.W (transform (householder (latticePoint 1 z)) A) =
        reflect hμ (latticePoint 1 z) (E.W A))
    (y : Point 2) (A : Tensor) :
    E.W (transform (householder y) A) = reflect hμ y (E.W A) :=
  extend hμ E.W h y A

theorem W_mirror_of_integral (E : ExteriorForm μ)
    (h : ∀ y : Point 2, (∃ q : ℕ, Odd q ∧ Affine.Rotated.IntegralAt q (householder y)) →
      ∀ A, E.W (transform (householder y) A) = reflect hμ y (E.W A))
    (y : Point 2) (A : Tensor) :
    E.W (transform (householder y) A) = reflect hμ y (E.W A) :=
  W_mirror hμ E (fun z hz => h _ (Affine.Rotated.odd_householder z hz)) y A

theorem outer_continuousAt {y : Point 2} (hy : y ≠ 0) (G : Outer μ) :
    ContinuousAt (fun z => outerReflect hμ z G) y :=
  tendsto_subtype_rng.mpr (reflectLp_continuousAt hμ hy G.val)

theorem eval_mirror (E : ExteriorForm μ)
    (h : ∀ z : Site, Odd (∑ d, (z d)^2) → ∀ A G,
      E.eval (transform (householder (latticePoint 1 z)) A) G =
        E.eval A (outerReflect hμ (latticePoint 1 z) G))
    (y : Point 2) (A : Tensor) (G : Outer μ) :
    E.eval (transform (householder y) A) G = E.eval A (outerReflect hμ y G) := by
  by_cases hy : y = 0
  · subst y
    have ho : outerReflect hμ 0 G = G := Subtype.ext (reflectLp_origin hμ _)
    rw [householder_origin, transform, one_mul, Matrix.transpose_one, mul_one, ho]
  have hc : Continuous (fun B : Tensor => E.eval B G) :=
    E.eval.continuous_of_finiteDimensional.clm_apply continuous_const
  have ht := ((hc.continuousAt.comp (transform_continuousAt hy A)).tendsto).comp
    (ray_tendsto y)
  have hr := (((E.eval A).continuous.continuousAt.comp (outer_continuousAt hμ hy G)).tendsto).comp
    (ray_tendsto y)
  refine tendsto_nhds_unique_of_eventuallyEq ht hr (.of_forall fun n => ?_)
  have he : outerReflect hμ (ray y n) G = outerReflect hμ (latticePoint 1 (normal y n)) G :=
    Subtype.ext (reflectLp_ray hμ y n G.val)
  change E.eval (transform (householder (ray y n)) A) G = E.eval A (outerReflect hμ (ray y n) G)
  rw [householder_ray, he, h _ (odd_normal y n)]

theorem eval_mirror_of_integral (E : ExteriorForm μ)
    (h : ∀ y : Point 2, (∃ q : ℕ, Odd q ∧ Affine.Rotated.IntegralAt q (householder y)) →
      ∀ A G, E.eval (transform (householder y) A) G = E.eval A (outerReflect hμ y G))
    (y : Point 2) (A : Tensor) (G : Outer μ) :
    E.eval (transform (householder y) A) G = E.eval A (outerReflect hμ y G) :=
  eval_mirror hμ E (fun z hz => h _ (Affine.Rotated.odd_householder z hz)) y A G

end StressTensor.Native.Rational
end
