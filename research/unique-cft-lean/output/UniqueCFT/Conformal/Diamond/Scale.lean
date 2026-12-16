module

public import UniqueCFT.Conformal.Diamond.Profile
public import UniqueCFT.Field.GNS.DilationTube
public import UniqueCFT.Field.GNS.Translation

/-! The real-time dilation isometry comes from the same Euclidean
scaling law by uniqueness of the Wick partner. On the dense polynomial
domain it acts by dilating every Hermitian test in the word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem scaleTest_apply (Δ t : ℝ) (f : RealTest) (x : Point 2) :
    scaleTest Δ t f x = Real.exp (t * (Δ-3)) * f (Real.exp (-t) • x) := by
  simp only [scaleTest, smul_apply, smul_eq_mul, pushScale_apply (Real.exp_pos _),
    Real.exp_neg, mul_sub, Real.exp_sub]
  rw [show t * 3 = (3 : ℕ) * t by push_cast; ring, Real.exp_natCast_mul]
  ring

theorem scaleTest_add (Δ s t : ℝ) :
    scaleTest Δ (s+t) = scaleTest Δ s ∘ scaleTest Δ t := by
  funext f
  ext x
  simp only [Function.comp_apply, scaleTest_apply, neg_add_rev, Real.exp_add, add_mul, smul_smul]
  ring

theorem scaleTest_dilation (Δ t : ℝ) (f : RealTest) :
    scaleTest Δ t f =
      (Real.exp (-t) ^ (Δ-3))⁻¹ • dilateTest (Real.exp (-t)) (Real.exp_pos _) f := by
  ext x
  rw [scaleTest_apply, smul_apply, smul_eq_mul, ← Real.exp_mul, neg_mul, Real.exp_neg (t * (Δ-3)), inv_inv]
  rfl

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- Simultaneous scale changes preserve each actual Wightman word. -/
theorem scale_preserves (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) : (GNS.family R).Preserves (scaleTest Δ t) := by
  intro u
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  let g := GNS.jointWeight Δ r u.length • GNS.jointDilation u.length r hr (GNS.tensor u)
  have hg (x : Config 2 u.length) :
      g x = ∏ i, (scaleTest Δ t (u.get i) (x i) : ℂ) := by
    simp only [g, smul_apply, smul_eq_mul, GNS.jointDilation_apply, GNS.tensor_apply,
      scaleTest_dilation, Complex.ofReal_mul, Finset.prod_mul_distrib, Fin.prod_const,
      GNS.jointWeight, Complex.ofReal_inv, inv_pow, Complex.ofReal_pow]
    rfl
  change GNS.moment R.W (u.map (scaleTest Δ t)) = GNS.moment R.W u
  rw [GNS.moment_map _ _ _ g hg]
  unfold g
  rw [(R.axioms.linear _).map_smul, smul_eq_mul, GNS.wightman_dilation hR hs]
  rfl

/-- The induced isometry of the GNS Hilbert space. -/
def scaleAction (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) (t : ℝ) :
    GNS.space R →ₗᵢ[ℂ] GNS.space R :=
  (scale_preserves hR hs t).action

theorem scaleAction_vector (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) (u : List RealTest) :
    scaleAction hR hs t (GNS.vector R u) = GNS.vector R (u.map (scaleTest Δ t)) :=
  (scale_preserves hR hs t).action_vector u

theorem scaleAction_vacuum (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (t : ℝ) : scaleAction hR hs t (GNS.vacuum R) = GNS.vacuum R :=
  scaleAction_vector hR hs t []

end UniqueCFT.Diamond
end
