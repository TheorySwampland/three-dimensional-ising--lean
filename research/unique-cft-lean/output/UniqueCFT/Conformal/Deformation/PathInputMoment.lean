module

public import UniqueCFT.Conformal.Deformation.PathSpatial
public import UniqueCFT.Conformal.Deformation.PathAmplitude
public import UniqueCFT.Conformal.Deformation.PatchImage
public import UniqueCFT.Conformal.Probe.Input

/-! Positive moments of the actual input likelihood in the free-box
experiment. The model endpoints need not coincide with this input.
The input patch is treated as a constant path in its own coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation.SpatialPath

open MeasureTheory Filter Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Mixture

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {Δ δ : ℝ}
    {K : CorrelationKernel} {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν p μ Δ f s}
    {ρ : Measure (Point 2)} {T : Set (Point 2)} {I : ℕ → Type} [∀ n, Finite (I n)]
    (X : SpatialPath ρ G.sites) (F : ∀ n, SpatialFamily ρ (I n))
    (A : ∀ n, ↥(G.sites n) → (F n).span) (q : PathParameter ν K δ)
    {R w r B : ℝ} {z b x₀ : Point 2} {dose : Point 2 → ℝ} {D : ℕ → Finset Site}

/-- Only the exterior input array appears in the local report hypothesis.
The interior input is identified by the exact spatial pairing. -/
theorem input_bound (t : ℕ) (h : PatchStep R w B z b b x₀ 0 0)
    (hr : w ≤ r) (hδ : 0 < δ) (hδ' : δ < 1)
    (hT : MeasurableSet T) (hρ : ρ = volume.restrict T) (hd : Measurable dose)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hA : DoseBound r Δ (T.indicator dose) w x₀)
    (ha : ∀ n i, ⇑(A n i).val =ᵐ[ρ] Spin.patchProfile ν p Δ (G.sampler n) dose z b b 0 i.val)
    (hc : ∀ n, ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b b 0 x) ∈ G.sites n)
    (hrep : ∀ᶠ n in atTop,
      let u := Spin.boxArray (D n) (X.input F (ball x₀ (2 * w))ᶜ A n)
      Probe.LocalReports ν (pathDose K) 18 (1 / (q.k : ℝ)) (patchImage w r x₀ 0 (patchMap z b b 0))
        (r * G.m n) (r * G.m n) u u) :
    ∀ᶠ n in atTop,
      let e := X.cutExperiment F A (ball x₀ (2 * w)) t n (D n)
      RpowBound e.reference e.input (4 / δ) 2 := by
  have hr' := h.scale.width.trans_le hr
  have hlim : Tendsto (fun n => 1 / (q.k : ℝ) * (r * G.m n)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp G.large).const_mul_atTop hr').const_mul_atTop q.positive
  have hq : 1 ≤ 4 / δ := by
    rw [le_div_iff₀ hδ, one_mul]
    exact hδ'.le.trans (by norm_num)
  have : IsFiniteMeasure (volume.restrict
      (scaledMap r x₀ 0 (patchMap z b b 0) '' patchRegion w r)) := h.finite_image hr 0
  filter_upwards [hrep, hlim.eventually (eventually_ge_atTop 1),
    h.eventually_amplitudes (ν := ν) G.limit hs hK hr hlo hhi hA] with n hn hm hv
  obtain ⟨hp, hmeas⟩ := X.box_input_pairing F A t n (D n) hr' hT hρ hd (ha n) (hc n)
  let e := X.cutExperiment F A (ball x₀ (2 * w)) t n (D n)
  exact e.input_of_local_reports q.collision q.windows q.positive q.size hn hm
    (h.patch hr 0) rfl rfl hp hmeas hv.1 hq q.small

end UniqueCFT.Observation.Deformation.SpatialPath
end
