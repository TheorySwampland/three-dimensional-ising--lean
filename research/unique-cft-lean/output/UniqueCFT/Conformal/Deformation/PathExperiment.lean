module

public import UniqueCFT.Conformal.Deformation.PathAmplitude
public import UniqueCFT.Conformal.Deformation.PatchSpatial
public import UniqueCFT.Conformal.Deformation.WindowStep
public import UniqueCFT.Conformal.Probe.GridTail
public import UniqueCFT.Conformal.Probe.Monotone

/-! Free-box log changes for one physical deformation. The exterior
window and the input moment may use different maps. The two endpoints
are identified directly with the even-cell spin profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Probe

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ R w r B δ d : ℝ} {K : CorrelationKernel}
    {b c z x₀ : Point 2} {φ ψ dose : Point 2 → ℝ}
    {T : Set (Point 2)} {ρ : Measure (Point 2)}
    {s : Scale} {f : RealTest} {G : Spin.AlignedGrid ν p μ Δ f s}
    {Y E : ℕ → Type}
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, InnerProductSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, MeasurableSpace (Y n)] [∀ n, BorelSpace (Y n)] [∀ n, FiniteDimensional ℝ (Y n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    {D : ℕ → Finset Site} {a u : ∀ n, ↥(G.sites n) → Y n}
    {b₀ b₁ g : ∀ n, ↥(G.sites n) → E n}

set_option maxHeartbeats 900000 in
theorem PatchStep.box_log_change (h : PatchStep R w B z b c x₀ φ ψ)
    (q : PathParameter ν K δ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hr : w ≤ r) (hw : w / r = 1 / q.k)
    (hd : DoseBound r Δ (T.indicator dose) w x₀)
    (hc : patchCost R w B b c ≤ refinementCost q.k * d) (hd' : 0 ≤ d)
    (hT : MeasurableSet T) (hρ : ρ = volume.restrict T) (hm : Measurable dose)
    (L : ∀ n, E n →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict (ball x₀ (2 * w))))
    (h₀ : ∀ n i, ⇑(L n (b₀ n i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c φ i.val)
    (h₁ : ∀ n i, ⇑(L n (b₁ n i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))]
      Spin.patchProfile ν p Δ (G.sampler n) dose z b c ψ i.val)
    (hc₀ : ∀ n, ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c φ x) ∈ G.sites n)
    (hc₁ : ∀ n, ∀ x ∈ T, dose x ≠ 0 → (G.sampler n).site (patchMap z b c ψ x) ∈ G.sites n)
    (hgrid : GridLimit atTop ν (pathDose K) 18 (1 / q.k)
      (patchImage w r x₀ 0 (patchMap z b c φ)) (fun n => r * G.m n) (fun n => r * G.m n)
      (fun n => Spin.boxArray (D n) (a n)) (fun n => Spin.boxArray (D n) (u n)))
    (hi : ∀ᶠ n in atTop,
      let e := boxExperiment (D n) (a n) (u n) (b₀ n) (b₁ n) (g n)
      RpowBound e.reference e.input (4 / δ) 2) :
    let e := fun n => boxExperiment (D n) (a n) (u n) (b₀ n) (b₁ n) (g n)
    LimL2Bound atTop (fun n => (e n).inputLaw)
      (fun n y => Real.log (Mixture.density (e n).p (e n).T y) -
        Real.log (Mixture.density (e n).p (e n).S y)) (q.cost * d ^ (1 - δ)) := by
  let e := fun n => boxExperiment (D n) (a n) (u n) (b₀ n) (b₁ n) (g n)
  have hf : IsFiniteMeasure (volume.restrict (scaledMap r x₀ 0 (patchMap z b c φ) '' patchRegion w r)) :=
    h.finite_image hr 0
  have hw' := h.scale.width
  have hr' := hw'.trans_le hr
  have hcost := h.scale.cost_nonneg
  have hW := pathWeight_pos K
  have hW' : 2 ≤ pathWeight K := (by norm_num : (2:ℝ) ≤ 8).trans (pathWeight_ge K)
  have he := hgrid.estimates q.collision q.windows q.positive q.size
    (pathDose_pos (ν := ν) G.limit hK)
    (M := ‖scaledMap r x₀ 0 (patchMap z b c φ) 0‖ + 4 * w / r) (by positivity)
    (h.image_measure_le hr 0) (h.patch hr 0)
    (by rw [← hw]; exact h.buffer hr 0)
  have he' := he.mono (mul_nonneg zero_le_two hcost) (mul_le_mul_of_nonneg_right hW' hcost)
  have ha := h.eventually_amplitudes (ν := ν) (M := fun n => G.m n) G.limit hs hK hr hlo hhi hd
  have hle : pathWeight K * patchCost R w B b c ≤ pathWeight K * refinementCost q.k * d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc hW.le
  have hsp := fun n => boxExperiment_spatial (ν := ν) (p := p) (P := G.sampler n) (D n)
    (a n) (u n) (g n) hr' rfl hT hρ hm h.measurable_first h.measurable_last
    (L n) (h₀ n) (h₁ n) (hc₀ n) (hc₁ n)
  exact Mixture.LocalExperiment.log_change_of_window_step e he' (Eventually.of_forall hsp) hi
    (ha.mono fun _ hx => hx.1) (ha.mono fun _ hx => hx.2.1) (ha.mono fun _ hx => hx.2.2)
    q.small (one_le_two.trans hW') hδ hδ' (mul_nonneg hW.le hcost) hle hd'

end UniqueCFT.Observation.Deformation
end
