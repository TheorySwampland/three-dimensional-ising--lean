module

public import UniqueCFT.Conformal.Diamond.CanonicalWindow

/-! Exact scaling of sharp profile states and their translation derivatives.
The norm estimate is inherited from the unitary dilation action itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

theorem testDerivative_pushScale {h : ℝ} (hh : 0 < h) (v : Point 2) (f : RealTest) :
    GNS.testDerivative v (pushScale h f) = h⁻¹ • pushScale h (GNS.testDerivative v f) := by
  have he : (pushScale h f : Point 2 → ℝ) = fun x => (h^3)⁻¹ * f (h⁻¹ • x) :=
    funext (pushScale_apply hh f)
  ext x
  have hs : HasFDerivAt (fun y : Point 2 => h⁻¹ • y)
      (h⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul h⁻¹
  have hd := (f.differentiableAt.hasFDerivAt.comp x hs).const_mul (h^3)⁻¹
  simp only [Function.comp_apply] at hd
  rw [GNS.testDerivative_apply, smul_apply, smul_eq_mul, pushScale_apply hh,
    GNS.testDerivative_apply, he, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

theorem one_smul_test (R : WightmanFamily 2) (a : ℝ) (f : RealTest) :
    GNS.one R (a • f) = a • GNS.one R f := (GNS.insertion R []).map_smul a f

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)

theorem one_pushScale {h : ℝ} (hh : 0 < h) (f : RealTest) :
    GNS.one R (pushScale h f) = h ^ (-Δ) • (scaleGroup hR hs).U (Real.log h) (GNS.one R f) := by
  rw [scaleGroup_one, scaleTest, Real.exp_log hh, one_smul_test, ← Real.rpow_def_of_pos hh,
    Real.rpow_neg hh.le, inv_smul_smul₀ (Real.rpow_pos_of_pos hh Δ).ne']

include hR hs in
theorem norm_one_pushScale {h : ℝ} (hh : 0 < h) (f : RealTest) :
    ‖GNS.one R (pushScale h f)‖ = ‖GNS.one R f‖ * h ^ (-Δ) := by
  rw [one_pushScale hR hs hh, norm_smul, Domain.norm_orbit, Real.norm_of_nonneg (by positivity),
    mul_comm]

include hR hs in
theorem norm_tangent_pushScale {h : ℝ} (hh : 0 < h) (v : Point 2) (f : RealTest) :
    ‖GNS.tangent R (pushScale h f) v‖ = ‖GNS.tangent R f v‖ * h ^ (-1 - Δ) := by
  change ‖GNS.one R (GNS.testDerivative v (pushScale h f))‖ =
    ‖GNS.one R (GNS.testDerivative v f)‖ * _
  rw [testDerivative_pushScale hh, one_smul_test, norm_smul,
    Real.norm_of_nonneg (by positivity), norm_one_pushScale hR hs hh,
    sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg_one]
  ring

/-- The energy estimate on precisely the windows used in Ward's identity. -/
theorem standardWindow_energy (p : Profile) (K : ℝ → Point 2 → Point 2 → GNS.space R) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖(standardWindow hR hs p K h).r.P time‖ ≤ C * h ^ (-1 - Δ) := by
  refine ⟨‖GNS.tangent R p.test time‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact (norm_tangent_pushScale hR hs hh time p.test).le

end UniqueCFT.Diamond
end
