module

public import UniqueCFT.Conformal.Deformation.PathSplit
public import UniqueCFT.Conformal.Deformation.PatchSpatial

/-! Exact spatial pairings in the common report space for the path.
The profile of the true input is independent of the two model profiles.
The same construction covers the global and the chart observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Contact Mixture
open Lattice.Collision

variable {ρ : Measure (Point 2)} {T : Set (Point 2)} {I : ℕ → Type}

section Experiment

variable {S : ℕ → Finset Site} (X : SpatialPath ρ S) (F : ∀ n, SpatialFamily ρ (I n))
    (A : ∀ n, ↥(S n) → (F n).span)

/-- Free-box experiment from a common physical cut of all three arrays. -/
abbrev cutExperiment (V : Set (Point 2)) (t n : ℕ) (D : Finset Site) :=
  boxExperiment D (X.part F Vᶜ t n) (X.input F Vᶜ A n)
    (X.part F V t n) (X.part F V (t + 1) n) (X.input F V A n)

end Experiment

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ : ℝ}
    {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s}
    (X : SpatialPath ρ G.sites) (F : ∀ n, SpatialFamily ρ (I n))
    (A : ∀ n, ↥(G.sites n) → (F n).span)
    {r w : ℝ} {z b c x₀ : Point 2} {φ ψ dose : Point 2 → ℝ} {t : ℕ}

/-- The two endpoint models on the active patch at any fixed stage. -/
theorem box_spatial (ht : t < X.count) (n : ℕ) (D : Finset Site)
    (hr : 0 < r) (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (hd : Measurable dose) (hφ : Measurable φ) (hψ : Measurable ψ)
    (h₀ : ∀ i, X.profile t n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (h₁ : ∀ i, X.profile (t + 1) n i =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b c ψ i.val)
    (hc₀ : ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c φ x) ∈ G.sites n)
    (hc₁ : ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c ψ x) ∈ G.sites n) :
    (X.cutExperiment F A (ball x₀ (2 * w)) t n D).Spatial (volume.restrict (patchRegion w r))
      (Probe.profile (field ν D (r * G.m n))
        (Probe.line (scaledMap r x₀ 0 (patchMap z b c φ)) (scaledMap r x₀ 0 (patchMap z b c ψ)))
        (fun y => cellScale ν p Δ r (G.m n) * amplitude r Δ (T.indicator dose) z b c x₀ φ y) 0)
      (Probe.profile (field ν D (r * G.m n))
        (Probe.line (scaledMap r x₀ 0 (patchMap z b c φ)) (scaledMap r x₀ 0 (patchMap z b c ψ)))
        (fun y => cellScale ν p Δ r (G.m n) * amplitude r Δ (T.indicator dose) z b c x₀ ψ y) 1) :=
  boxExperiment_spatial (P := G.sampler n) D _ _ _ hr rfl hT hρ hd hφ hψ
    (X.piece F (ball x₀ (2 * w)) n).subtypeₗᵢ
    (fun i => (X.part_ae F _ ht.le n i).trans (ae_restrict_of_ae (h₀ i)))
    (fun i => (X.part_ae F _ ht n i).trans (ae_restrict_of_ae (h₁ i))) hc₀ hc₁

/-- When the active signal is the true input, its pairing can be
transported before instantiating the two restricted sensor spaces.
The exterior report and both model signals can be chosen freely. -/
private theorem input_spatial {B F Y : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S D : Finset Site} (a u : ↥S → B) (b₀ b₁ g : ↥S → F)
    {m : Measure Y} {ξ η : Spin.Pattern D → Y → ℝ}
    (h : (boxExperiment D u u g g g).Spatial m ξ η) :
    let e := boxExperiment D a u b₀ b₁ g
    Probe.Pairing m (interiorSignal e.L e.U) (interiorSignal e.L e.U) ξ ξ ∧
      ∀ σ, Measurable (ξ σ) :=
  ⟨h.first,h.first_measurable⟩

/-- The same construction for the actual input. It may include a
deterministic mask and need not coincide with either model. -/
theorem box_input_pairing (t n : ℕ) (D : Finset Site)
    (hr : 0 < r) (hT : MeasurableSet T) (hρ : ρ = volume.restrict T) (hd : Measurable dose)
    (ha : ∀ i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b b 0 i.val)
    (hc : ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b b 0 x) ∈ G.sites n) :
    let e := X.cutExperiment F A (ball x₀ (2 * w)) t n D
    let ξ := Probe.profile (field ν D (r * G.m n))
      (Probe.line (scaledMap r x₀ 0 (patchMap z b b 0)) (scaledMap r x₀ 0 (patchMap z b b 0)))
      (fun y => cellScale ν p Δ r (G.m n) * amplitude r Δ (T.indicator dose) z b b x₀ 0 y) 0
    Probe.Pairing (volume.restrict (patchRegion w r)) (interiorSignal e.L e.U)
      (interiorSignal e.L e.U) ξ ξ ∧ ∀ σ, Measurable (ξ σ) := by
  let V := ball x₀ (2 * w)
  have ha' (i : ↥(G.sites n)) : ⇑(X.input F V A n i).val =ᵐ[ρ.restrict V]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b b 0 i.val :=
    (X.input_ae F V A n i).trans (ae_restrict_of_ae (ha i))
  have h := boxExperiment_spatial (P := G.sampler n) (b₀ := X.input F V A n)
    (b₁ := X.input F V A n) D (X.input F Vᶜ A n) (X.input F Vᶜ A n) (X.input F V A n)
    hr rfl hT hρ hd measurable_zero measurable_zero (X.piece F V n).subtypeₗᵢ ha' ha' hc hc
  exact input_spatial (X.part F Vᶜ t n) (X.input F Vᶜ A n)
    (X.part F V t n) (X.part F V (t+1) n) (X.input F V A n) h

end UniqueCFT.Observation.Deformation.SpatialPath
end

