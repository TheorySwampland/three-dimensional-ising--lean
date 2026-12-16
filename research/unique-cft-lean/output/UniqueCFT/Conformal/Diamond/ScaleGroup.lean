module

public import UniqueCFT.Conformal.Diamond.WordFlow
public import UniqueCFT.Conformal.Diamond.Scale
public import UniqueCFT.Field.GNS.Derivative
import UniqueCFT.Field.GNS.SchwartzMotion

/-! Strong continuity of the physical dilation group on the actual
GNS Hilbert space. Scaling the test arguments is a continuous linear
coordinate change and the additional field weight is continuous. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

theorem scaleTest_tendsto (Δ : ℝ) (f : RealTest) :
    Tendsto (fun t => scaleTest Δ t f) (𝓝 0) (𝓝 f) := by
  let e := fun t : ℝ => (ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Real.exp (-t)) (Real.exp_pos _).ne') : Point 2 ≃L[ℝ] Point 2)
  have hc : Continuous (fun t => (e t).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro x
    change Continuous (fun t : ℝ => Real.exp (-t) • x)
    fun_prop
  have h₀ : (e 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ (Point 2) := by
    apply ContinuousLinearMap.ext
    intro x
    change Real.exp (-(0 : ℝ)) • x = x
    simp
  have ht : Tendsto (fun t : ℝ => Real.exp (t * (Δ-3))) (𝓝 0) (𝓝 1) :=
    (show Continuous fun t : ℝ => Real.exp (t * (Δ-3)) by fun_prop).tendsto' 0 1 (by simp)
  have hv := ht.smul (GNS.tendsto_schwartz_comp (e := e) (hc.tendsto' 0 _ h₀) f)
  rw [one_smul] at hv
  refine hv.congr fun t => ?_
  ext x
  rw [scaleTest_apply, smul_apply, smul_eq_mul]
  rfl

theorem scaleTest_left (Δ : ℝ) (f : RealTest) :
    Tendsto (fun t => scaleTest Δ t f) (𝓝[≤] 0) (𝓝 f) :=
  (scaleTest_tendsto Δ f).mono_left nhdsWithin_le_nhds

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- The finite action of dilations on test words. -/
def scaleFlow (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) : WordFlow R where
  test := scaleTest Δ
  zero := funext (scaleTest_zero Δ)
  add := scaleTest_add Δ
  preserves := scale_preserves hR hs

/-- The dilation group with parameter equal to log length. -/
def scaleGroup (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) :
    OneParameterUnitaryGroup (GNS.space R) :=
  (scaleFlow hR hs).group (scaleTest_left Δ)

theorem scaleGroup_apply (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) (ξ : GNS.space R) :
    (scaleGroup hR hs).U t ξ = scaleAction hR hs t ξ := rfl

theorem scaleGroup_vector (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) (u : List RealTest) :
    (scaleGroup hR hs).U t (GNS.vector R u) = GNS.vector R (u.map (scaleTest Δ t)) :=
  scaleAction_vector hR hs t u

/-- The physical dilation law on a single field. -/
theorem scaleGroup_one (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) (f : RealTest) :
    (scaleGroup hR hs).U t (GNS.one R f) = GNS.one R (scaleTest Δ t f) :=
  scaleGroup_vector hR hs t [f]

end UniqueCFT.Diamond
end
