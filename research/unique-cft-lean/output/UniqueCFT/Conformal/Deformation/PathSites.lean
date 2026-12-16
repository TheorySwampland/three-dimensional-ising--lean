module

public import UniqueCFT.Conformal.Deformation.PathExterior
public import UniqueCFT.Conformal.Deformation.PathParameter
public import UniqueCFT.Conformal.Probe.GridLimit

/-! Uniform passage to fine physical grids in one patch. The bound on
the rescaled susceptibility uses only the limiting two-point coefficient.
The free box is permitted to grow independently at each mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling (Space)
open Metric Set QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter
open QFTModel.Ising3D.QuantumFieldTheory

variable {R Q w r B Δ δ : ℝ} {b c z x₀ : Space} {φ ψ : Space → ℝ}
    {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {f : RealTest}
    {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s} {K : CorrelationKernel}
    {m : ℕ → ℕ}

theorem tendsto_cellMesh (G : Spin.AlignedGrid ν p μ Δ f s) (hr : 0 < r) :
    Tendsto (fun n => r * G.m n) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp G.large).const_mul_atTop hr

theorem PatchStep.eventually_sites (h : PatchStep R w B z b c x₀ φ ψ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hr : w ≤ r) (hsup : ∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z b c φ),
      Overlap.evenSite (r * G.m n) x ∈ box (m n)) :
    ∀ᶠ n in atTop, 0 < (G.m n : ℝ) ∧ 1 ≤ w / r * (r * G.m n) ∧
      Spin.doseFactor ν p Δ r (G.m n : ℝ)⁻¹ ≤ 2 * radial K 1 ∧
      (box (m n)).Nonempty ∧
      ∀ᵐ x ∂volume.restrict (patchImage w r x₀ 0 (patchMap z b c φ)),
        Overlap.evenSite (r * G.m n) x ∈ box (m n) := by
  have hw := h.scale.width
  have hr' := hw.trans_le hr
  have ha : (0 : Space) ∈ patchRegion w r := Metric.mem_ball_self (by positivity)
  filter_upwards [Spin.eventually_doseFactor G.limit hs hK hr',
    Probe.atTop_mesh (tendsto_cellMesh G hr') (div_pos hw hr') 1] with n hn he
  exact ⟨by exact_mod_cast G.positive n, he, hn.2,
    ⟨_, hsup n _ ⟨_, ha, rfl⟩⟩, (h.image_ae hr 0).mono (hsup n)⟩

namespace SpatialPath

variable {ρ : Measure Space} {t : ℕ} (X : SpatialPath ρ G.sites)
    {I : ℕ → Type} (F : ∀ n, SpatialFamily ρ (I n))

/-- The input and the model refine together. The limiting physical
width is exactly the reciprocal refinement chosen for the path. -/
theorem gridLimit_of_reports (q : PathParameter ν K δ)
    (A : ∀ n, ↥(G.sites n) → (F n).span) (hr : 0 < r)
    (hrep : ∀ᶠ n in atTop, Probe.LocalReports ν (pathDose K) 18 (1 / (q.k : ℝ))
      (patchImage w r x₀ 0 (patchMap z b c φ)) (r * G.m n) (r * G.m n)
      (Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))
      (Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)))
    (hquiet : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop,
      Probe.Quiet (patchImage w r x₀ 0 (patchMap z b c φ)) τ (r * G.m n)
        (Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))) :
    Probe.GridLimit atTop ν (pathDose K) 18 (1 / (q.k : ℝ))
      (patchImage w r x₀ 0 (patchMap z b c φ)) (fun n => r * G.m n) (fun n => r * G.m n)
      (fun n => Spin.boxArray (box (m n)) (X.part F (ball x₀ (2 * w))ᶜ t n))
      (fun n => Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)) :=
  ⟨tendsto_cellMesh G hr, tendsto_cellMesh G hr, hrep, hquiet⟩

end SpatialPath
end UniqueCFT.Observation.Deformation
end
