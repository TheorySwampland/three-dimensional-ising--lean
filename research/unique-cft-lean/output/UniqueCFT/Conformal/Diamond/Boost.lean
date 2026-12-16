module

public import UniqueCFT.Conformal.Diamond.BoostGeometry
public import UniqueCFT.Conformal.Diamond.Profile
public import UniqueCFT.Field.GNS.Translation

/-! Boosted scalar tests and their vacuum action. The isometry is
constructed directly from the Lorentz part of Wightman invariance.
The sign of the rapidity on test arguments is opposite to that on
the spacetime point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open MeasureTheory QFTModel.Ising3D

/-- Pullback by an inverse boost; the Jacobian is one. -/
def boostTest (j : Fin 2) (t : ℝ) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (boostEquiv j t).symm f

theorem boostTest_apply (j : Fin 2) (t : ℝ) (f : RealTest) (x : Point 2) :
    boostTest j t f x = f ((boostEquiv j t).symm x) := rfl

theorem boostTest_adjoint (j : Fin 2) (t : ℝ) (f : RealTest) (x : Point 2) :
    boostTest j t f x = f ((metricAdjoint (boostMatrix j t)).mulVec x) := by
  rw [boostMatrix_adjoint]
  rfl

@[simp] theorem boostTest_zero (j : Fin 2) (f : RealTest) : boostTest j 0 f = f := by
  ext x
  rw [boostTest_adjoint, boostMatrix_adjoint, neg_zero, boostMatrix_apply, Motion.identity]

theorem integral_boostTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 2) (t : ℝ) (p : Profile) {h : ℝ} (hh : 0 < h) (F : Point 2 → E) :
    (∫ x, boostTest j t (pushScale h p.test) x • F x) =
      ∫ z, movingTest F 0 (boost j) (h,t,z) ∂p.shape.μ := by
  rw [← (boost_preserving j t).integral_comp
    (boostEquiv j t).toHomeomorph.measurableEmbedding
    (fun x => boostTest j t (pushScale h p.test) x • F x)]
  simp only [boostTest_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [integral_pushScale hh, p.integral_shape]
  simp only [map_smul, boostEquiv_apply, movingTest, mul_zero, Real.exp_zero, one_smul]

/-- The Wightman Lorentz axiom supplies a symmetry of all word moments. -/
theorem boost_preserves (R : WightmanFamily 2) (j : Fin 2) (t : ℝ) :
    (GNS.family R).Preserves (boostTest j t) := by
  intro u
  let g : Test 2 u.length := SchwartzMap.productTensor fun i =>
    SchwartzMap.postcompCLM Complex.ofRealCLM (boostTest j t (u.get i))
  have hg (x : Config 2 u.length) : g x = ∏ i, (boostTest j t (u.get i) (x i) : ℂ) := by
    unfold g
    rw [SchwartzMap.productTensor_apply]
    rfl
  change GNS.moment R.W (u.map (boostTest j t)) = GNS.moment R.W u
  rw [GNS.moment_map _ u _ g hg, GNS.moment]
  symm
  apply R.axioms.invariant.2 _ (boostMatrix j t) (boostMatrix_proper j t)
  intro x
  simp only [hg, GNS.tensor_apply, boostTest_adjoint]

/-- The induced action on the same cyclic Hilbert space. -/
def boostAction (R : WightmanFamily 2) (j : Fin 2) (t : ℝ) :
    GNS.space R →ₗᵢ[ℂ] GNS.space R := (boost_preserves R j t).action

theorem boostAction_vector (R : WightmanFamily 2) (j : Fin 2) (t : ℝ)
    (u : List RealTest) :
    boostAction R j t (GNS.vector R u) = GNS.vector R (u.map (boostTest j t)) :=
  (boost_preserves R j t).action_vector u

end UniqueCFT.Diamond
end
