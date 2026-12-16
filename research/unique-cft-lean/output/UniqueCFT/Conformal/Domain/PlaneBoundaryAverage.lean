module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryKernel
public import UniqueCFT.Conformal.Domain.PlaneBoundaryIntegral
public import UniqueCFT.Conformal.Domain.PlaneBoundaryProfile

/-! Averaging a displaced insertion commutes with every joint-vector
matrix element. The representative only needs to match the Euclidean
Fourier integral on the positive cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set OSReconstruction
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open Diamond.Domain.Magnetic.Plane (Profile)
open scoped Topology InnerProductSpace

variable {m : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

theorem integral_test {F : ℝ → Test 2 m} (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ v : Test 2 m, (∀ ξ, physics v ξ = ∫ t, physics (F t) ξ) ∧
      ∀ (h : Pair E R) (u : space R),
        ⟪u,h.joint m v⟫_ℂ = ∫ t, ⟪u,h.joint m (F t)⟫_ℂ := by
  obtain ⟨v,hv⟩ := exists_compact_integral hc hs
  refine ⟨v, fun ξ => ?_, fun h u => hv ((innerSL ℂ u).comp (h.joint m))⟩
  exact hv (((BoundedContinuousFunction.evalCLM ℂ ξ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Config 2 m) ℂ)).comp physics)

variable (J : Insertion) {f : RealTest} {c b : ℝ} (p : Profile)

theorem Insertion.euclidean_matrix (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (_hb : 0 < b) (ψ : Test 2 m) (h : Pair E R) (u : space R)
    {k : ℕ} (hk : Diamond.Domain.HeatField.scale k ≤ b) {w : Source 2 (m+1)}
    (hw : ∀ ξ, PositiveMomenta ξ →
      section43FourierLaplaceIntegral 2 (m+1) ⟨w.f,w.ordered⟩ (momenta ξ) =
        ∫ τ : ℝ, (p.ρ k τ : ℂ) * insertFrequency f s (c+τ) (b-τ) ψ ξ) :
    ⟪u,h.ket w⟫_ℂ = ∫ τ : ℝ, p.ρ k τ •
      ⟪u,h.joint (m+1) (J.test f s 0 (c+τ) (b-τ) ψ)⟫_ℂ := by
  let F := fun τ : ℝ => J.test f s 0 (c+τ) (b-τ) ψ
  have hmem (τ : ℝ) (hτ : τ ∈ tsupport (p.ρ k)) : τ ∈ Ioo (-c) b := by
    have ha := p.support k hτ
    exact ⟨(neg_neg_of_pos hc).trans ha.1,ha.2.trans_le hk⟩
  have hf' (τ : ℝ) (hτ : τ ∈ tsupport (p.ρ k)) : ContinuousAt F τ :=
    (J.euclideanOn hf s c b ψ).continuousAt (isOpen_Ioo.mem_nhds (hmem τ hτ))
  have ht : HasCompactSupport (fun τ => p.ρ k τ • F τ) := (p.compact k).smul_right
  obtain ⟨v,hv,hv'⟩ := integral_test (E := E) (R := R) (p.weighted_continuous hf') ht
  have hm : Matches w v := by
    apply matches_of_physics
    intro ξ hξ
    rw [hw ξ hξ, hv]
    apply integral_congr_ae
    refine .of_forall fun τ => ?_
    dsimp only
    rw [← Complex.coe_smul, map_smul, smul_apply, smul_eq_mul]
    by_cases hτ : p.ρ k τ = 0
    · simp [hτ]
    have hτ' := hmem τ (subset_closure hτ)
    have ha : 0 < c + τ := by linarith [hτ'.1]
    unfold F
    rw [J.formula _ _ _ ha (sub_pos.mpr hτ'.2) _ _ hξ]
    simp [realPhase]
  rw [← h.joint_eq_ket hm, hv']
  apply integral_congr_ae
  refine .of_forall fun τ => ?_
  dsimp only
  rw [← Complex.coe_smul, map_smul, inner_smul_right, Complex.real_smul]

theorem Insertion.euclidean_limit (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (ψ : Test 2 m) (h : Pair E R) (u : space R) :
    Tendsto (fun k => ∫ τ : ℝ, p.ρ k τ •
      ⟪u,h.joint (m+1) (J.test f s 0 (c+τ) (b-τ) ψ)⟫_ℂ) atTop
      (𝓝 ⟪u,h.joint (m+1) (J.test f s 0 c b ψ)⟫_ℂ) := by
  let G := fun τ : ℝ => ⟪u,h.joint (m+1) (J.test f s 0 (c+τ) (b-τ) ψ)⟫_ℂ
  have he : ∀ᶠ τ in 𝓝 (0 : ℝ), ContinuousAt G τ := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hc) hb] with τ hτ
    have ht := (J.euclideanOn hf s c b ψ).continuousAt (isOpen_Ioo.mem_nhds hτ)
    exact continuousAt_const.inner ((h.joint (m+1)).continuous.continuousAt.comp ht)
  simpa only [G, add_zero, sub_zero] using p.scalar_limit he

end UniqueCFT.GNS.Spectrum.Wick
end
