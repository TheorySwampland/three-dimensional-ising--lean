module

public import UniqueCFT.Conformal.Deformation.PathExperiment
public import UniqueCFT.Conformal.Deformation.PathSites
public import UniqueCFT.Conformal.Deformation.InputCover
public import UniqueCFT.Conformal.Deformation.PathInputMoment
public import UniqueCFT.Conformal.Deformation.StageBound

/-! A single deformation step for an enlarged spatial path. The same
pair of outer and inner Hilbert spaces implements the endpoints and
the true input. Free boxes cover both image patches simultaneously. -/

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
theorem step_of_limits (q : PathParameter ν K δ) (ht : t < X.count)
    (A : ∀ n, ↥(G.sites n) → (F n).span)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (h : PatchStep R w B z b c x₀ φ ψ) (h' : PatchStep R w B z a a x₀ 0 0)
    (hQ : R ≤ Q) (hr : w ≤ r) (hw : w / r = 1 / (q.k : ℝ))
    (u : StageBound ρ Q r w Δ z b c x₀ φ dose)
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
    (hcost : patchCost R w B b c ≤ refinementCost q.k * d) (hd₀ : 0 ≤ d)
    (hgrid : ∀ m : ℕ → ℕ,
      (∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z b c φ),
        Overlap.evenSite (r * G.m n) x ∈ box (m n)) →
      (∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
        Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
          (Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))) →
      Probe.GridLimit atTop ν (pathDose K) 18 (1 / q.k)
        (patchImage w r x₀ 0 (patchMap z b c φ)) (fun n => r * G.m n) (fun n => r * G.m n)
        (fun n => Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))
        (fun n => Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)))
    (hin : ∀ m : ℕ → ℕ,
      (∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z a a 0),
        Overlap.evenSite (r * G.m n) x ∈ box (m n)) →
      ∀ᶠ n in atTop,
        let v := Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)
        Probe.LocalReports ν (pathDose K) 18 (1 / q.k) (patchImage w r x₀ 0 (patchMap z a a 0))
          (r * G.m n) (r * G.m n) v v) :
    (X.path F).Step atTop (fun n => Spin.mass ν (G.sites n))
      (fun n => Signal.linear (A n) Spin.value) t (q.cost * d ^ (1 - δ)) := by
  have hextra := h'.input_cover G hr
  refine X.step_of_patch F ht A u.regular h hQ hr u.support hv hv' hextra ?_
  intro m hem _ hsup hquiet
  let V := ball x₀ (2 * w)
  have hi := X.input_bound F A q t h' hr hδ hδ' hT hρ hm' hs hK hlo hhi hd' ha hc'
    (D := fun n => box (m n)) (hin m hem)
  exact h.box_log_change (G := G) q hδ hδ' hs hK hlo hhi hr hw hd hcost hd₀ hT hρ hm
    (fun n => (X.piece F V n).subtypeₗᵢ)
    (b₀ := X.part F V t) (b₁ := X.part F V (t + 1)) (g := X.input F V A)
    (fun n i => (X.part_ae F V ht.le n i).trans (ae_restrict_of_ae (hv n i)))
    (fun n i => (X.part_ae F V ht n i).trans (ae_restrict_of_ae (hv' n i)))
    hc₀ hc₁ (hgrid m hsup hquiet) hi

end UniqueCFT.Observation.Deformation.SpatialPath
end
