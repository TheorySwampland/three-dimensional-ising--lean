module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryAverage
public import UniqueCFT.Conformal.Domain.PlaneBoundaryDamping
public import UniqueCFT.Conformal.Domain.PlaneBoundaryPacket
public import UniqueCFT.Conformal.Domain.PlaneBoundaryPrepend
public import UniqueCFT.Conformal.Domain.PlaneBoundaryReal

/-! Integrating real-time insertions reconstructs the ordinary test
obtained by prepending a real letter. The two positive heat parameters
remain independent. Joint vectors of the reconstructed smeared tests
therefore satisfy the adjoint identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology InnerProductSpace ComplexConjugate

variable {m n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}
    {f : RealTest} {c b : ℝ} (J : Insertion) (h : Pair E R)

theorem prepend_congr (hf : HasCompactSupport (f : Point 2 → ℝ)) {φ ψ : Test 2 m}
    (he : ∀ ξ, PositiveMomenta ξ → physics φ ξ = physics ψ ξ) :
    h.joint (m+1) (prependTest f φ) = h.joint (m+1) (prependTest f ψ) := by
  refine h.joint_congr fun ξ hξ => ?_
  rw [physics_prepend f hf _ _ (prependTest_apply _ _) ξ,
    physics_prepend f hf ψ _ (prependTest_apply _ _) ξ, he _ hξ.tail]

theorem Insertion.integrated (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hc : 0 < c) (hb : 0 < b) (ψ q : Test 2 m)
    (hq : ∀ ξ, PositiveMomenta ξ → physics q ξ = damping b (totalTail ξ) * physics ψ ξ)
    (x : space R) :
    (∫ s : ℝ, ⟪x,h.joint (m+1) (J.test f s s c b ψ)⟫_ℂ) =
      ⟪x,(timeHeat R).T c (h.joint (m+1) (prependTest f q))⟫_ℂ := by
  obtain ⟨w,hw,hw'⟩ := integral_test (E := E) (R := R)
    (J.real f hf hc hb ψ) (J.compact f hf hc hb ψ)
  rw [← hw' h x]
  apply congrArg (fun v => ⟪x,v⟫_ℂ)
  apply h.joint_heat hc
  intro ξ hξ
  rw [hw, physics_prepend f hf q _ (prependTest_apply _ _) ξ,
    totalTail_head, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  simp only [J.formula _ _ _ hc hb _ _ hξ, insertFrequency, hq _ hξ.tail]
  ring

theorem Insertion.integrated_symmetric (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hc : 0 < c) (hb : 0 < b) (φ : Test 2 n) (ψ : Test 2 m) :
    (∫ s : ℝ, ⟪h.joint n φ,h.joint (m+1) (J.test f s s c b ψ)⟫_ℂ) =
      ∫ s : ℝ, ⟪h.joint (n+1) (J.test f s s b c φ),h.joint m ψ⟫_ℂ := by
  obtain ⟨u,_,hu,_,_⟩ := exists_damped φ
  obtain ⟨v,_,hv,_,_⟩ := exists_damped ψ
  have ht (r : ℝ) (hr : 0 < r) (x y : space R) :
      ⟪(timeHeat R).T r x,y⟫_ℂ = ⟪x,(timeHeat R).T r y⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hr.le _ _
  rw [J.integrated h hf hc hb ψ (v b) (hv _ hb), ← ht c hc, ← h.joint_heat hc (hu _ hc),
    h.joint_prepend_symmetric, h.joint_heat hb (hv _ hb), ← ht b hb, ← inner_conj_symm,
    ← J.integrated h hf hb hc φ (u c) (hu _ hc), ← integral_conj]
  exact integral_congr_ae (.of_forall fun s => inner_conj_symm _ _)

end UniqueCFT.GNS.Spectrum.Wick
end
