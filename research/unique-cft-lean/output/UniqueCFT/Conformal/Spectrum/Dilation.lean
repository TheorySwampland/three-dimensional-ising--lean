module

public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Conformal.Diamond.DilationAction

/-! Physical dilations relabel every real field graph. Their action on the
net is independent of the nonzero scalar weight on individual tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Geometry
open Diamond (scaleTest scaleTest_apply scaleTest_zero scaleTest_add dilationUnitary)

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

def scaleLetter (Δ s : ℝ) : RealTest ≃ RealTest where
  toFun := scaleTest Δ s
  invFun := scaleTest Δ (-s)
  left_inv := fun f => by simp only [← Function.comp_apply (f := scaleTest _ _),
    ← scaleTest_add, neg_add_cancel, scaleTest_zero]
  right_inv := fun f => by simp only [← Function.comp_apply (f := scaleTest _ _),
    ← scaleTest_add, add_neg_cancel, scaleTest_zero]

theorem supported_smul (O : Set (Point 2)) (f : RealTest) {a : ℝ} (ha : a ≠ 0) :
    Supported O f ↔ Supported O (a • f) := by
  have h : tsupport (⇑(a • f)) = tsupport (⇑f) := by
    unfold tsupport
    congr 1
    ext x
    simp [Function.mem_support,ha]
  unfold Supported HasCompactSupport
  rw [h]

theorem supported_scaleTest (Δ s : ℝ) (O : Set (Point 2)) (f : RealTest) :
    Supported O f ↔ Supported ((fun x => Real.exp s • x) '' O) (scaleTest Δ s f) := by
  let g : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp s) (Real.exp_pos _).ne')
  refine (supported_smul O f (Real.exp_pos (s * (Δ-3))).ne').trans
    (supported_precompose g.toHomeomorph (f' := scaleTest Δ s f) ?_)
  intro x
  rw [scaleTest_apply,Real.exp_neg]
  rfl

theorem localAlg_dilation (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    {h : ℝ} (hh : 0 < h) (O : Set (Point 2)) :
    Wedge.conjugate (dilationUnitary hR hs h) (localAlg R O) =
      localAlg R ((fun x => h • x) '' O) := by
  have hr : Relabel R (dilationUnitary hR hs h) (scaleLetter Δ (Real.log h)) :=
    Diamond.scaleGroup_vector hR hs _
  apply hr.localAlg
  intro f
  change Supported O f ↔ Supported ((fun x => h • x) '' O) (scaleTest Δ (Real.log h) f)
  simpa only [Real.exp_log hh] using supported_scaleTest Δ (Real.log h) O f

end UniqueCFT.GNS.Spectrum.Edge
end
