module

public import UniqueCFT.Conformal.Radial.Primary
public import UniqueCFT.Conformal.Radial.Spectrum
import Mathlib.Tactic.Linarith

/-! Density of finite combinations of radial modes extends the primary
pairing identity to every vector carried by a smaller sphere, and
then to an arbitrary square-integrable local observable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Module.End
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    {c : Point 2} {u w : Space μ}

include hμ in
theorem mode_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Space μ →L[ℝ] F}
    (h : ∀ e : ℝ, ∀ x, Mode hcf.1 e x → A x = B x) : A = B := by
  let T := S hcf.1 1
  let V : Submodule ℝ (Space μ) := ⨆ b, eigenspace T.toLinearMap b
  have hd : Dense (V : Set (Space μ)) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.orthogonal_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (S_compact hμ hcf.1 one_pos)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
  have hk : V ≤ (A-B).ker := by
    refine iSup_le fun b x hx => ?_
    change A x - B x = 0
    by_cases hzero : x = 0
    · simp [hzero]
    have he : S hcf.1 1 x = b • x := mem_eigenspace_iff.mp hx
    have hb := (eigen_bounds hμ hcf hzero he).1
    exact sub_eq_zero.mpr (h (-Real.log b) x (mode_of_one hμ hcf (by
      rw [neg_neg,Real.exp_log hb,he])))
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (show A x - B x = 0 from
    closure_minimal (show (V : Set (Space μ)) ⊆ (A-B).ker from hk)
      (A-B).isClosed_ker (hd x))

private theorem in_unit (hr : 0 < r) (hc : r + radius c ≤ 1) :
    radius c < 1 := by linarith

theorem Primary.transmit_mode (hu : Primary hμ hcf.1 d u) (hw : Mode hcf.1 e w)
    (hr : 0 < r) (hc : r + radius c ≤ 1) :
    ⟪u,transmit hμ hcf.1 c r w⟫ = r^d * ⟪u,w⟫ := by
  have he := Primary.pair hμ hcf hu hw (in_unit hr hc)
  have hs : transmit hμ hcf.1 c r w = r^e • fieldAt hμ hcf.1 e w c := by
    rw [fieldAt_eq hμ hcf hw hr hc,smul_inv_smul₀ (Real.rpow_pos_of_pos hr e).ne']
  rw [hs]
  calc
    _ = r^e * ⟪u,fieldAt hμ hcf.1 e w c⟫ := real_inner_smul_right u (fieldAt hμ hcf.1 e w c) (r^e)
    _ = _ := by
      rw [he]
      by_cases h : d = e
      · rw [h]
      · rw [mode_orthogonal hμ hcf hu.mode hw h,mul_zero,mul_zero]

theorem Primary.transmit_pair (hu : Primary hμ hcf.1 d u)
    (hr : 0 < r) (hc : r + radius c ≤ 1) (w : Space μ) :
    ⟪u,transmit hμ hcf.1 c r w⟫ = r^d * ⟪u,w⟫ := by
  have he : (innerSL ℝ u).comp (transmit hμ hcf.1 c r) = r^d • innerSL ℝ u :=
    mode_ext hμ hcf fun _ _ hw => Primary.transmit_mode hμ hcf hu hw hr hc
  exact DFunLike.congr_fun he w

theorem Primary.place_pair (hu : Primary hμ hcf.1 d u)
    (hr : 0 < r) (hc : r + radius c ≤ 1) {x : Ambient μ}
    (hx : x ∈ localSpace μ (inside 1)) :
    ⟪u.val,place hμ hcf.1 c r x⟫ = r^d * ⟪u.val,x⟫ := by
  have hh := Primary.transmit_pair hμ hcf hu hr hc ((sphere μ).orthogonalProjectionOnto x)
  rw [transmit_project hμ hcf hr hc hx,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hh
  exact hh

end UniqueCFT.Radial
end
