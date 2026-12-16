module

public import UniqueCFT.Conformal.Deformation.PathSites
public import UniqueCFT.Conformal.Deformation.StageBound
public import UniqueCFT.Conformal.ObservationBoundCellExterior

/-! A fixed local deformation produces a genuine refining sequence of
exterior reports. The common observation space may already be restricted
to a window, and either report can contain an additional mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling (Space)
open Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter
open QFTModel.Ising3D.QuantumFieldTheory

variable {R Q w r B Δ δ : ℝ} {b c b' c' z x₀ : Space} {φ ψ χ dose d' : Space → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {f : RealTest}
    {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s} {K : CorrelationKernel}
    {m : ℕ → ℕ} {ρ : Measure Space}

section General

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    {L : ∀ n, E n →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict (ball x₀ (2 * w))ᶜ)}
    {v a : ∀ n, ↥(G.sites n) → E n}

/-- This bound applies to the actual exterior law as well as the
comparison of a model against that law. -/
theorem eventually_localReports (q : PathParameter ν K δ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (u : StageBound ρ Q r w Δ z b c x₀ φ dose)
    (u' : StageBound ρ Q r w Δ z b' c' x₀ χ d')
    (h : PatchStep R w B z b c x₀ φ ψ) (hQ : R ≤ Q) (hr : w ≤ r)
    (hw : w / r = 1 / (q.k : ℝ)) (hρ : ρ ≤ volume)
    (hv : ∀ n i, ⇑(L n (v n i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))ᶜ]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (ha : ∀ n i, ⇑(L n (a n i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))ᶜ]
      Spin.patchProfile ν p Δ (G.sampler n) d' z b' c' χ i.val)
    (hsup : ∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z b c φ),
      Overlap.evenSite (r * G.m n) x ∈ box (m n)) :
    ∀ᶠ n in atTop, Probe.LocalReports ν (pathDose K) 18 (1 / (q.k : ℝ))
      (patchImage w r x₀ 0 (patchMap z b c φ)) (r * G.m n) (r * G.m n)
      (Spin.boxArray (box (m n)) (v n)) (Spin.boxArray (box (m n)) (a n)) := by
  have hc := (h.domain x₀ (by rw [sub_self, norm_zero]; linarith [h.scale.width])).trans hQ
  have hd := u.restrict (ball x₀ (2 * w))ᶜ
  have hd' := u'.restrict (ball x₀ (2 * w))ᶜ
  rw [← hw]
  filter_upwards [h.eventually_sites (G := G) hs hK hr hsup] with n hn
  obtain ⟨hm, ht, hf, hne, he⟩ := hn
  exact h.localReports hr hm ht le_rfl hf (Measure.restrict_le_self.trans hρ) hlo hhi
    u.regular u'.regular hc hd.support hd'.support hd.dose hd'.dose (hv n) (ha n) hne he

end General

namespace SpatialPath

variable (X : SpatialPath ρ G.sites) {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n)) {t : ℕ}

/-- The physical path and its input, both restricted to the exterior
of the current step, give the complete lattice hypothesis for the
collision estimates. -/
theorem gridLimit (q : PathParameter ν K δ) (ht : t ≤ X.count)
    (A : ∀ n, ↥(G.sites n) → (F n).span)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (u : StageBound ρ Q r w Δ z b c x₀ φ dose)
    (u' : StageBound ρ Q r w Δ z b' c' x₀ χ d')
    (h : PatchStep R w B z b c x₀ φ ψ) (hQ : R ≤ Q) (hr : w ≤ r)
    (hw : w / r = 1 / (q.k : ℝ)) (hρ : ρ ≤ volume)
    (hv : ∀ n i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (ha : ∀ n i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) d' z b' c' χ i.val)
    (hsup : ∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z b c φ),
      Overlap.evenSite (r * G.m n) x ∈ box (m n))
    (hquiet : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
      Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
        (Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))) :
    Probe.GridLimit atTop ν (pathDose K) 18 (1 / (q.k : ℝ))
      (patchImage w r x₀ 0 (patchMap z b c φ)) (fun n => r * G.m n) (fun n => r * G.m n)
      (fun n => Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))
      (fun n => Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)) := by
  refine X.gridLimit_of_reports F q A (h.scale.width.trans_le hr) ?_ hquiet
  let U := (ball x₀ (2 * w))ᶜ
  exact eventually_localReports (G := G) (m := m) (E := fun n => ↥(X.piece F U n))
    (L := fun n => (X.piece F U n).subtypeₗᵢ)
    (v := X.part F U t) (a := X.input F U A)
    q hs hK hlo hhi u u' h hQ hr hw hρ
    (fun n i => (X.part_ae F U ht n i).trans (ae_restrict_of_ae (hv n i)))
    (fun n i => (X.input_ae F U A n i).trans (ae_restrict_of_ae (ha n i))) hsup

end SpatialPath
end UniqueCFT.Observation.Deformation
end
