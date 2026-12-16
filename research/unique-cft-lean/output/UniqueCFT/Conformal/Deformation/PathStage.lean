module

public import UniqueCFT.Conformal.Deformation.PathChange
public import UniqueCFT.Conformal.Deformation.InputReport

/-! A uniform log estimate for one supported change between two stages
of a physical observation. The only assumptions here are deterministic
geometric and profile bounds and the specified scale-covariant limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ R Q w r B δ d : ℝ} {K : CorrelationKernel}
    {a b c z x₀ : Point 2} {φ ψ dose inputDose : Point 2 → ℝ}
    {T : Set (Point 2)} {ρ : Measure (Point 2)}
    {s : Scale} {f : RealTest} {G : Spin.AlignedGrid ν p μ Δ f s}
    {I : ℕ → Type} [∀ n, Finite (I n)] {t : ℕ}
    (X : SpatialPath ρ G.sites) (F : ∀ n, SpatialFamily ρ (I n))

set_option maxHeartbeats 900000 in
theorem step_of_stage (q : PathParameter ν K δ) (ht : t < X.count)
    (A : ∀ n, ↥(G.sites n) → (F n).span)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (h : PatchStep R w B z b c x₀ φ ψ) (h' : PatchStep R w B z a a x₀ 0 0)
    (hQ : R ≤ Q) (hr : w ≤ r) (hw : w / r = 1 / (q.k : ℝ))
    (u : StageBound ρ Q r w Δ z b c x₀ φ dose)
    (u' : StageBound ρ Q r w Δ z a a x₀ 0 inputDose)
    (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (hm : Measurable dose) (hm' : Measurable inputDose)
    (hd : DoseBound r Δ (T.indicator dose) w x₀)
    (hd' : DoseBound r Δ (T.indicator inputDose) w x₀)
    (hv : ∀ n i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (hv' : ∀ n i, X.profile (t + 1) n i =ᵐ[ρ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c ψ i.val)
    (ha : ∀ n i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) inputDose z a a 0 i.val)
    (hc₀ : ∀ n, ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c φ x) ∈ G.sites n)
    (hc₁ : ∀ n, ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c ψ x) ∈ G.sites n)
    (hc' : ∀ n, ∀ x ∈ T, inputDose x ≠ 0 → (G.sampler n).site (patchMap z a a 0 x) ∈ G.sites n)
    (hcost : patchCost R w B b c ≤ refinementCost q.k * d) (hd₀ : 0 ≤ d) :
    (X.path F).Step atTop (fun n => Spin.mass ν (G.sites n))
      (fun n => Signal.linear (A n) Spin.value) t (q.cost * d ^ (1 - δ)) := by
  have hρle : ρ ≤ volume := hρ.trans_le Measure.restrict_le_self
  exact X.step_of_limits F q ht A hs hK hlo hhi hδ hδ' h h' hQ hr hw u hT hρ hm hm'
    hd hd' hv hv' ha hc₀ hc₁ hc' hcost hd₀
    (fun m => X.gridLimit F (m := m) q ht.le A hs hK hlo hhi u u' h hQ hr hw hρle hv ha)
    (X.input_reports F q A hs hK hlo hhi u' h' hQ hr hw hρle ha)

end UniqueCFT.Observation.Deformation.SpatialPath
end
