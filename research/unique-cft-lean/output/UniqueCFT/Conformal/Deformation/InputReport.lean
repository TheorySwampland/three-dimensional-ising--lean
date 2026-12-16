module

public import UniqueCFT.Conformal.Deformation.InputCover
public import UniqueCFT.Conformal.Deformation.PathLimit

/-!
The actual input can serve as both model and input for the conditional
moment estimate on its own image. The geometry of the changing model
appears only in the choice of the physical patch.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling

open Metric Overlap

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s}
    {R w B r : ℝ} {z a x₀ : Point 2} {dose : Point 2 → ℝ}
    {ρ : Measure (Point 2)} {I : ℕ → Type}

open QFTModel.Ising3D.QuantumFieldTheory

namespace SpatialPath

variable {K : CorrelationKernel} {δ Q : ℝ}
    (X : SpatialPath ρ G.sites) (F : ∀ n, SpatialFamily ρ (I n))

theorem input_reports (q : PathParameter ν K δ) (A : ∀ n, ↥(G.sites n) → (F n).span)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (u : StageBound ρ Q r w Δ z a a x₀ 0 dose)
    (h : PatchStep R w B z a a x₀ 0 0)
    (hQ : R ≤ Q) (hr : w ≤ r) (hw : w / r = 1 / (q.k : ℝ)) (hρ : ρ ≤ volume)
    (ha : ∀ n i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z a a 0 i.val)
    (m : ℕ → ℕ) (hsup : ∀ n, ∀ x ∈ patchImage w r x₀ 0 (patchMap z a a 0),
      evenSite (r * G.m n) x ∈ box (m n)) :
    ∀ᶠ n in atTop,
      let v := Spin.boxArray (box (m n)) (X.input F (ball x₀ (2 * w))ᶜ A n)
      Probe.LocalReports ν (pathDose K) 18 (1 / (q.k : ℝ))
        (patchImage w r x₀ 0 (patchMap z a a 0)) (r * G.m n) (r * G.m n) v v := by
  let D := (ball x₀ (2 * w))ᶜ
  have hv := X.input_exterior F A D ha
  exact eventually_localReports (G := G) (m := m) (E := fun n => ↥(X.piece F D n))
    (L := fun n => (X.piece F D n).subtypeₗᵢ)
    (v := X.input F D A) (a := X.input F D A)
    q hs hK hlo hhi u u h hQ hr hw hρ hv hv hsup

end SpatialPath

end UniqueCFT.Observation.Deformation
end
