module

public import UniqueCFT.Conformal.Diamond.Boost
public import UniqueCFT.Conformal.Diamond.WordFlow
public import UniqueCFT.Field.GNS.Derivative
import UniqueCFT.Field.GNS.SchwartzMotion

/-! The real Lorentz boosts of the Wightman family form strongly
continuous one-parameter unitary groups. The continuity proof uses
only linear changes of coordinates in the Schwartz topology. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D Matrix Filter
open scoped Topology

theorem boostMatrix_add (j : Fin 2) (s t : ℝ) :
    boostMatrix j (s+t) = boostMatrix j s * boostMatrix j t := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [boostMatrix, Real.sinh_add, Real.cosh_add, mul_apply, Fin.sum_univ_succ] <;> ring

theorem boostTest_add (j : Fin 2) (s t : ℝ) :
    boostTest j (s+t) = boostTest j s ∘ boostTest j t := by
  funext f
  ext x
  simp only [Function.comp_apply, boostTest_adjoint, boostMatrix_adjoint, neg_add_rev]
  rw [boostMatrix_add, mulVec_mulVec]

theorem boostTest_tendsto (j : Fin 2) (f : RealTest) :
    Tendsto (fun t => boostTest j t f) (𝓝 0) (𝓝 f) := by
  let L := fun t => (boostEquiv j t).symm.toContinuousLinearMap
  have he (t : ℝ) (x : Point 2) : L t x = (boost j).act (-t,x) :=
    boostMatrix_apply j (-t) x
  have hc : Continuous L := by
    apply continuous_clm_apply.mpr
    intro x
    simp_rw [he]
    exact (boost j).smooth.continuous.comp (continuous_neg.prodMk continuous_const)
  have h₀ : L 0 = ContinuousLinearMap.id ℝ (Point 2) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [he, neg_zero, Motion.identity]
    rfl
  exact GNS.tendsto_schwartz_comp (e := fun t => (boostEquiv j t).symm)
    (hc.tendsto' 0 _ h₀) f

variable (R : WightmanFamily 2)

/-- Induced flow of each of the two boost directions. -/
def boostFlow (j : Fin 2) : WordFlow R where
  test := boostTest j
  zero := funext (boostTest_zero j)
  add := boostTest_add j
  preserves := boost_preserves R j

/-- Boosts in the OS one-parameter group convention. -/
def boostGroup (j : Fin 2) : OneParameterUnitaryGroup (GNS.space R) :=
  (boostFlow R j).group fun f => (boostTest_tendsto j f).mono_left nhdsWithin_le_nhds

theorem boostGroup_apply (j : Fin 2) (t : ℝ) (ξ : GNS.space R) :
    (boostGroup R j).U t ξ = boostAction R j t ξ := rfl

theorem boostGroup_vector (j : Fin 2) (t : ℝ) (u : List RealTest) :
    (boostGroup R j).U t (GNS.vector R u) = GNS.vector R (u.map (boostTest j t)) :=
  boostAction_vector R j t u

theorem boostGroup_one (j : Fin 2) (t : ℝ) (f : RealTest) :
    (boostGroup R j).U t (GNS.one R f) = GNS.one R (boostTest j t f) :=
  boostGroup_vector R j t [f]

end UniqueCFT.Diamond
end
