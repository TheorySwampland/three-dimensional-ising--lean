module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryAverage
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplace
public import UniqueCFT.Conformal.Domain.PlaneBoundaryRecord

/-! A plane insertion between two strictly positive heat intervals.
The point limit is tested against the total family of ordered vectors.
On the Euclidean side it is an L² limit in the field law. In frequency
coordinates it is a scalar approximate identity after the two fixed
heat intervals have made the insertion a Schwartz test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Coupling
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Reading Estimate Trace)
open Diamond.Domain (HeatField)
open scoped InnerProductSpace Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n m : ℕ} {c b : ℝ} {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)
    (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {F : Reading globalGerm μ.toMeasure}
    (P : Estimate F (D.receiving hμ h hE)) (Q : Trace F) (J : Insertion)

include P Q in
theorem Plane.inserted_pairing {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (u : OrderedTest n) (v : OrderedTest m)
    {ψ : Test 2 m} (hψ : Matches (orderedSource v) ψ) :
    ⟪h.word u,(timeHeat R).T c (F.field (D.identification hμ h hE) f s
      ((timeHeat R).T b (h.word v)))⟫_ℂ =
    ⟪h.word u,h.joint (m+1) (J.test f s 0 c b ψ)⟫_ℂ := by
  have ht (x y : space R) : ⟪(timeHeat R).T c x,y⟫_ℂ = ⟪x,(timeHeat R).T c y⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hc.le x y
  rw [← ht, ← h.word_heat hc.le, ← D.word_matrix hμ h hE P hf s hb]
  obtain ⟨g,hg,he,q,hq,hlim⟩ := Q.approx f hf s
  let U := shiftWord hc.le u
  let V := shiftWord hb.le v
  have h₁ := ((continuous_reflectedReading hμ U V).tendsto _).comp hlim
  have h₂ := J.euclidean_limit Q.profile hf s hc hb ψ h (h.word u)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [HeatField.scale_tendsto.eventually (ge_mem_nhds hb)] with k hk
  have hs := Q.profile.support_layer_in_gap (he k) hk
  let W := insertWord hb (hg k) hs v
  have hw := J.euclidean_matrix Q.profile hf s hc hb ψ h (h.word u) hk
    (w := orderedSource (shiftWord hc.le W))
    (fun _ hξ => insert_laplace hb hc (hg k) hs v hψ f s _ (he k) hξ)
  refine hw.symm.trans ?_
  change ⟪h.word u,h.word (shiftWord hc.le W)⟫_ℂ = _
  rw [h.word_heat, ← ht, ← h.word_heat hc.le]
  exact h.inner_insertWord hμ hE D.eval U v hb (hg k) hs (hq k)

include P Q in
theorem Plane.inserted_word {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (s : ℝ) (hc : 0 < c) (hb : 0 < b) (v : OrderedTest m)
    {ψ : Test 2 m} (hψ : Matches (orderedSource v) ψ) :
    (timeHeat R).T c (F.field (D.identification hμ h hE) f s
      ((timeHeat R).T b (h.word v))) = h.joint (m+1) (J.test f s 0 c b ψ) := by
  apply ext_inner_left ℂ
  exact h.total_words.induction
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (fun u => D.inserted_pairing hμ h hE P Q J hf s hc hb u.2 v hψ)
    (by simp) (fun _ _ hx hy => by rw [inner_add_left, inner_add_left, hx, hy])
    (fun _ _ hx => by rw [inner_smul_left, inner_smul_left, hx])

end UniqueCFT.GNS.Spectrum.Wick
end
