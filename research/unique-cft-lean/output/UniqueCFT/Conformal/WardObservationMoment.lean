module

public import UniqueCFT.Conformal.WardObservationReadout
public import UniqueCFT.Conformal.ObservationBoundDensityLimit
public import UniqueCFT.Lattice.Observation.CellBall
public import UniqueCFT.Observation.MaskLogTable

/-! Ball and full-test second moments on an aligned finite observation.
The only remaining moment estimate in this module is the deformation
bound for masked likelihoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling
open QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {K : CorrelationKernel} (e : G.Report)

theorem reference_eq (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (n : ℕ) (x : e.Sample n) :
    e.readout n (e.observation n 0 x) =
      Sampling.readout ν p (G.sampler n) (3 * s.L) f x.1 + ⟪e.test n, x.2.1⟫ :=
  e.reference_readout n (g := f) (e.testVector n)
    (fun y hy => ⟨hy, (hf y hy).trans (by linarith [s.hL])⟩) (integrable_test _ _) x

theorem outsideReadout_eq (h : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (n : ℕ) (z : ↥(grid G.N G.K)) {u : ℝ} (hu : s.TestRadius u) (x : e.Sample n) :
    e.outsideReadout h n z u x =
      Sampling.readout ν p (G.sampler n) (3 * s.L) (outsideTest f (gridCenter G.N z) u) x.1 +
        ⟪e.outside h n z u, x.2.1⟫ := by
  refine e.reference_readout n (v := e.outside h n z u)
    (g := outsideTest f (gridCenter G.N z) u) ?_ ?_
    ((integrable_test _ _).indicator measurableSet_closedBall.compl) x
  · apply Filter.EventuallyEq.trans (e.outside_vector h n z hu)
    filter_upwards with y
    by_cases hy : y ∈ Metric.closedBall (gridCenter G.N z) u <;>
      simp [outsideTest, hy, testProfile]
  · intro y hy
    have h' : f y ≠ 0 := by
      intro hz
      apply hy
      simp [outsideTest, Set.indicator, hz]
    exact ⟨h', (hf y h').trans (by linarith [s.hL])⟩

theorem readout_difference (h : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (n : ℕ) (z : ↥(grid G.N G.K)) {u : ℝ} (hu : s.TestRadius u) (x : e.Sample n) :
    e.readout n (e.observation n 0 x) - e.outsideReadout h n z u x =
      Sampling.readout ν p (G.sampler n) (3 * s.L)
        ((Metric.closedBall (gridCenter G.N z) u).indicator f) x.1 +
        ⟪e.test n - e.outside h n z u, x.2.1⟫ := by
  rw [e.reference_eq hf, e.outsideReadout_eq h hf _ z hu, ← sub_add_sub_comm,
    inner_sub_left, readout_sub_outside ν p _ _ f.continuous.measurable
      (B := ‖f.toBoundedContinuousFunction‖) (fun y => f.toBoundedContinuousFunction.norm_coe_le_norm y)]

theorem measurePreserving_noise (n : ℕ) :
    MeasurePreserving (fun x : e.Sample n => x.2.1) (e.sampleMeasure n)
      (stdGaussian (e.family n).span) :=
  (e.measurePreserving_first_noise n).comp measurePreserving_snd

theorem memLp_reference (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (n : ℕ) :
    MemLp (e.readout n ∘ e.observation n 0) 2 (e.sampleMeasure n) := by
  have hi : MemLp (fun x : e.Sample n => Sampling.readout ν p (G.sampler n) (3 * s.L) f x.1)
      2 (e.sampleMeasure n) := (readout_memLp ν p _ _ f).comp_fst (e.noiseMeasure n)
  have hw := (L2Bound.of_gaussian_projection (e.measurePreserving_noise n) (e.test n)).memLp
  exact (memLp_congr_ae (.of_forall fun x => (e.reference_eq hf n x).symm)).mp (hi.add hw)

theorem limL2_outside (h : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hβ : s.β = 3 - Δ)
    (z : ↥(grid G.N G.K)) {u : ℝ} (hu : s.TestRadius u) :
    LimL2Bound atTop e.sampleMeasure
      (fun n x => e.readout n (e.observation n 0 x) - e.outsideReadout h n z u x)
      (ballCost K Δ ‖f.toBoundedContinuousFunction‖ * u ^ s.β) := by
  exact limL2_ball (ν := ν) (Ω := e.Sample) (ρ := e.sampleMeasure)
    (F := fun n => e.readout n ∘ e.observation n 0)
    (G := fun n => e.outsideReadout h n z u) (m := id)
    (E := fun n => (e.family n).span) (v := fun n => e.test n - e.outside h n z u)
    (W := fun n (x : e.Sample n) => x.2.1) (σ := fun n (x : e.Sample n) => x.1) G.limit hs hK hlo hhi
    G.regular.radius hu hβ G.sampler tendsto_id f.continuous.measurable
    (fun y => f.toBoundedContinuousFunction.norm_coe_le_norm y) (gridCenter G.N z)
    (.of_forall fun _ => measurePreserving_fst) (.of_forall e.measurePreserving_noise)
    (.of_forall fun n => (e.outside_norm h n z hu).le)
    (.of_forall fun n => .of_forall fun x => e.readout_difference h hf n z hu x)

variable {D : e.Logs} {C c₀ A : ℝ}

/-- The deterministic likelihood estimates now imply every second-moment
condition in the finite-grid theorem. No estimate on any test annulus
or on the noise is left as a hypothesis. -/
theorem limGridMoment (h : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hβ : s.β = 3 - Δ)
    (hd : MaskedLog.Deformation s atTop e.sampleMeasure D C c₀)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hC : 0 ≤ C) (hA : C * (2 : ℝ) ^ (1 - s.δ) ≤ A) :
    MaskedContrast.LimGridMoment s atTop e.sampleMeasure
      (fun n => (D n).contrast (timeParameter s.h))
      (fun n => e.readout n ∘ e.observation n 0) (e.outsideReadout h)
      A (ballCost K Δ ‖f.toBoundedContinuousFunction‖) :=
  hd.gridMoment G.mesh G.radius hsmall hc (timeParameter_sq _) hC hA
    (.of_forall (e.memLp_reference hf))
    (fun z _ hz => .of_forall fun n => e.outsideReadout_zero h hf n z hz)
    (fun z _ _ _ hu => e.limL2_outside h hf hs hK hlo hhi hβ z hu)

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
