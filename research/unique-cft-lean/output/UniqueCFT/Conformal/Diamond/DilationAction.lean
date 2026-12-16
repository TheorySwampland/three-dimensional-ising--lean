module

public import UniqueCFT.Conformal.Diamond.WindowPower
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Physical unitary dilations and the associated change of width on
one-field vectors. Translation covariance holds on the whole Hilbert
space, including vectors reached by modular differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)

/-- Dilation by h as a surjective isometry. Only positive h are used. -/
def dilationUnitary (h : ℝ) : Geometry.Wedge.Motion (GNS.space R) where
  toLinearEquiv := {
    ((scaleGroup hR hs).U (Real.log h)).toLinearMap with
    invFun := (scaleGroup hR hs).U (-Real.log h)
    left_inv := by
      intro x
      change (scaleGroup hR hs).U _ ((scaleGroup hR hs).U _ x) = _
      rw [← ContinuousLinearMap.comp_apply, ← (scaleGroup hR hs).add, neg_add_cancel,
        (scaleGroup hR hs).zero, one_apply_eq_self]
    right_inv := by
      intro x
      change (scaleGroup hR hs).U _ ((scaleGroup hR hs).U _ x) = _
      rw [← ContinuousLinearMap.comp_apply, ← (scaleGroup hR hs).add, add_neg_cancel,
        (scaleGroup hR hs).zero, one_apply_eq_self] }
  norm_map' := Domain.norm_orbit _ _

theorem dilationUnitary_vacuum (h : ℝ) :
    dilationUnitary hR hs h (GNS.vacuum R) = GNS.vacuum R :=
  scaleAction_vacuum hR hs _

theorem translation_dilation {h : ℝ} (hh : 0 < h) (x : Point 2) :
    (GNS.translation R x).comp ((scaleGroup hR hs).U (Real.log h)) =
      ((scaleGroup hR hs).U (Real.log h)).comp (GNS.translation R (h⁻¹ • x)) := by
  have he : GNS.shift x ∘ scaleTest Δ (Real.log h) =
      scaleTest Δ (Real.log h) ∘ GNS.shift (h⁻¹ • x) := by
    funext f
    ext y
    simp only [Function.comp_apply, GNS.shift_apply, scaleTest_apply, Real.exp_neg,
      Real.exp_log hh, smul_sub]
  apply GNS.Family.ext_on_vectors
  intro u
  change GNS.translation R x ((scaleGroup hR hs).U _ (GNS.vector R u)) =
    (scaleGroup hR hs).U _ (GNS.translation R _ (GNS.vector R u))
  rw [scaleGroup_vector, GNS.translation_vector, GNS.translation_vector, scaleGroup_vector,
    List.map_map, List.map_map, he]

/-- The scalar weight is kept separate from the unitary action. -/
def changeWidth (h : ℝ) : GNS.space R →L[ℝ] GNS.space R :=
  h ^ (-Δ) • ((scaleGroup hR hs).U (Real.log h)).restrictScalars ℝ

theorem norm_changeWidth {h : ℝ} (hh : 0 < h) (x : GNS.space R) :
    ‖changeWidth hR hs h x‖ = ‖x‖ * h ^ (-Δ) := by
  change ‖h ^ (-Δ) • (scaleGroup hR hs).U (Real.log h) x‖ = _
  rw [norm_smul, Domain.norm_orbit, Real.norm_of_nonneg (by positivity), mul_comm]

theorem changeWidth_one {h : ℝ} (hh : 0 < h) (f : RealTest) :
    changeWidth hR hs h (GNS.one R f) = GNS.one R (pushScale h f) :=
  (one_pushScale hR hs hh f).symm

theorem changeWidth_tangent {h : ℝ} (hh : 0 < h) (v : Point 2) (f : RealTest) :
    GNS.tangent R (pushScale h f) v = h⁻¹ • changeWidth hR hs h (GNS.tangent R f v) := by
  change GNS.one R (GNS.testDerivative v (pushScale h f)) =
    h⁻¹ • changeWidth hR hs h (GNS.one R _)
  rw [testDerivative_pushScale hh, one_smul_test, changeWidth_one hR hs hh]

theorem changeWidth_translation {h : ℝ} (hh : 0 < h) (x : Point 2) (ξ : GNS.space R) :
    GNS.translation R x (changeWidth hR hs h ξ) =
      changeWidth hR hs h (GNS.translation R (h⁻¹ • x) ξ) := by
  have he := DFunLike.congr_fun (translation_dilation hR hs hh x) ξ
  change (GNS.translation R x).restrictScalars ℝ (h ^ (-Δ) • (scaleGroup hR hs).U _ ξ) =
    h ^ (-Δ) • (scaleGroup hR hs).U _ (GNS.translation R (h⁻¹ • x) ξ)
  rw [map_smul]
  exact congrArg (h ^ (-Δ) • ·) he

end UniqueCFT.Diamond
end
