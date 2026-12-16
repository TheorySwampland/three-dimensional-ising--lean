module

public import UniqueCFT.Conformal.WardObservationMoment
public import UniqueCFT.Observation.CellIndependence

/-! Spin support and spin parity of the actual test readings. The
conditional noise average is taken at fixed microscopic spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open scoped RealInnerProductSpace

/-- Simultaneous sign reversal preserves the two independent Gaussian
records, including directions not used by the likelihood. -/
theorem gaussian_pair_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    MeasurePreserving (MeasurableEquiv.neg (E × E))
      ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  have h : MeasurePreserving (fun x : E => -x) (stdGaussian E) (stdGaussian E) :=
    ⟨measurable_id.neg, stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)⟩
  exact h.prod h

theorem readout_flip (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (R : ℝ) (g : Point 2 → ℝ) (σ : SpinConfiguration) :
    readout ν p P R g (fun x => !σ x) = -readout ν p P R g σ := by
  have hf (x : Site) : spinValue (fun y => !σ y) x = -spinValue σ x := by
    unfold spinValue
    cases h : σ x <;> simp [h]
  unfold readout
  simp_rw [hf, mul_neg, integral_neg]
  rw [mul_neg]

namespace Spin.AlignedGrid.Report

open Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- The averaged reference cosine is a reading of the central half-unit
ball, without any lattice enlargement built into the support. -/
theorem central_reads (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (n : ℕ) :
    Reads (G.sampler n) (Metric.closedBall 0 (1/2))
      (noiseMean (e.noiseMeasure n) (fun x => Real.cos (e.readout n (e.observation n 0 x)))) := by
  apply Reads.noiseMean
  filter_upwards with w
  intro σ τ h
  simp only [e.reference_eq hf]
  have hread : Reads (G.sampler n) (Metric.closedBall 0 (1/2))
      (Sampling.readout ν p (G.sampler n) (3 * s.L) f) :=
    reads_readout ν p _ (fun x _ hx => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hf x hx))
  rw [hread σ τ h]

theorem central_even (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (n : ℕ) :
    SpinEven (noiseMean (e.noiseMeasure n)
      (fun x => Real.cos (e.readout n (e.observation n 0 x)))) := by
  intro σ
  have h : MeasurePreserving (MeasurableEquiv.neg (e.Noise n))
      (e.noiseMeasure n) (e.noiseMeasure n) := gaussian_pair_neg
  unfold noiseMean
  rw [← h.integral_comp' (fun w => Real.cos (e.readout n (e.observation n 0 ((fun x => !σ x), w))))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change Real.cos (e.readout n (e.observation n 0 ((fun x => !σ x), -w))) = _
  simp only [e.reference_eq hf, readout_flip, Prod.fst_neg, inner_neg_right, ← neg_add, Real.cos_neg]

/-- Both terms of the truncated cosine difference depend on the field
outside the smaller ball. -/
theorem shell_reads (h : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (n : ℕ) (z : ↥(grid G.N G.K)) {u : ℝ} (hu : s.TestRadius u) (hu1 : u ≤ 1) :
    ReadsExterior (G.sampler n) (gridCenter G.N z) u
      (noiseMean (e.noiseMeasure n) (fun x => Real.cos (e.outsideReadout h n z u x) -
        Real.cos (e.outsideReadout h n z (2 * u) x))) := by
  let A : Set (Point 2) := {x | ‖x‖ ≤ 3 * s.L ∧ u ≤ dist x (gridCenter G.N z)}
  have hread (t : ℝ) (ht : u ≤ t) :
      Reads (G.sampler n) A (Sampling.readout ν p (G.sampler n) (3 * s.L)
        (outsideTest f (gridCenter G.N z) t)) := by
    apply reads_readout
    intro x hx hx'
    refine ⟨hx, ht.trans ?_⟩
    by_contra! he
    exact hx' (Set.indicator_of_notMem (not_not.mpr (Metric.mem_closedBall.mpr he.le)) _)
  refine ⟨3 * s.L, Reads.noiseMean ?_⟩
  filter_upwards with w
  intro σ τ he
  simp only [e.outsideReadout_eq h hf n z hu, e.outsideReadout_eq h hf n z (hu.double hu1),
    hread u le_rfl σ τ he, hread (2 * u) (by linarith [hu.pos]) σ τ he]

end Spin.AlignedGrid.Report
end UniqueCFT.Observation
end
