module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryJoint
public import UniqueCFT.Conformal.Domain.PlaneBoundaryExtension

/-! Strong boundary values of the smeared plane insertion. A left heat
factor is removed after comparing all matrix elements. On the right
the damped representatives converge in the Schwartz topology. Their
limit agrees with the original tail on positive momenta, also after
prepending the field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Reading Estimate Trace)
open Diamond.Domain.Magnetic (mem_core smear evolved)
open scoped InnerProductSpace Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {m : ℕ} {b : ℝ} {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)
    (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {F : Reading globalGerm μ.toMeasure}
    (P : Estimate F (D.receiving hμ h hE)) (Q : Trace F)

include P Q

theorem Plane.smeared_joint {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hb : 0 < b) (ψ q : Test 2 m)
    (hq : ∀ ξ, PositiveMomenta ξ → physics q ξ = damping b (totalTail ξ) * physics ψ ξ) :
    smear (timeGroup R Diamond.time) (F.field (D.identification hμ h hE) f)
      ((timeHeat R).T b (h.joint m ψ)) = h.joint (m+1) (prependTest f q) := by
  let J := standardInsertion
  let y := (timeHeat R).T b (h.joint m ψ)
  let V := evolved (timeGroup R Diamond.time) (F.field (D.identification hμ h hE) f) y
  let X := h.joint (m+1) (prependTest f q)
  let G := Classical.choice ((P.spatial (D.transfer hμ h hE)).exists_slice hf)
  have hi : Integrable V := G.integrable (mem_core (timeHeat R) hb (h.joint m ψ))
  have he (c : ℝ) (hc : 0 < c) :
      (timeHeat R).T c (∫ s : ℝ, V s) = (timeHeat R).T c X := by
    apply ext_inner_left ℂ
    intro x
    rw [← ((timeHeat R).T c).integral_comp_comm hi,
      ← integral_inner (((timeHeat R).T c).integrable_comp hi)]
    refine Eq.trans ?_ (J.integrated h hf hc hb ψ q hq x)
    refine integral_congr_ae (.of_forall fun s => ?_)
    exact congrArg (fun w => ⟪x,w⟫_ℂ) (D.inserted_motion hμ h hE P Q J hf s hc hb ψ)
  have ht (x : space R) :
      Tendsto (fun c => (timeHeat R).T c x) (𝓝[>] 0) (𝓝 x) :=
    groupHeat_tendsto (positiveSpectrum R Diamond.time time_future) x
  refine tendsto_nhds_unique (ht _) ((ht X).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (he c hc).symm

theorem Plane.smeared_tendsto {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (ψ : Test 2 m) :
    Tendsto (fun t => smear (timeGroup R Diamond.time) (F.field (D.identification hμ h hE) f)
      ((timeHeat R).T t (h.joint m ψ))) (𝓝[>] 0) (𝓝 (h.joint (m+1) (prependTest f ψ))) := by
  obtain ⟨q,q₀,he,h₀,ht⟩ := exists_damped ψ
  rw [← prepend_congr h hf h₀]
  have hs := (((h.joint (m+1)).comp (prependTest f)).continuous.tendsto q₀).comp ht
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (D.smeared_joint hμ h hE P Q hf ht' ψ (q t) (he t ht')).symm

theorem Plane.word_tendsto {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (v : List RealTest) :
    Tendsto (fun t => smear (timeGroup R Diamond.time) (F.field (D.identification hμ h hE) f)
      ((timeHeat R).T t (vector R v))) (𝓝[>] 0) (𝓝 (vector R (f :: v))) := by
  have ht := D.smeared_tendsto hμ h hE P Q hf (tensor v)
  rw [h.joint_tensor, h.joint_prepend] at ht
  exact ht

end UniqueCFT.GNS.Spectrum.Wick
end
