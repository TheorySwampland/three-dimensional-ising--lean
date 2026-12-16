module

public import UniqueCFT.Conformal.WardObservationTest
public import UniqueCFT.Conformal.ObservationBoundGridExtra
public import UniqueCFT.Conformal.ObservationBoundDensityAligned
public import UniqueCFT.Lattice.Observation.CellLocation

/-! Realization of the core truncations in an enlarged observation space.
The reference signal is read at parameter zero, so an arbitrary bounded
measurable restriction can be paired without a change of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- The additional subspace can be embedded into any larger report.
This assumption is fulfilled by adjoining the finite truncation family. -/
def ContainsTruncations : Prop :=
  ∀ n, (truncatedFamily s G.N G.K Δ f).span ≤ (e.family n).span

/-- Total extension, by zero on unused grid positions and radii. -/
def outside (h : e.ContainsTruncations) (n : ℕ) (z : Position) (u : ℝ) : (e.family n).span := by
  classical
  let F := truncatedFamily s G.N G.K Δ f
  exact if hz : z ∈ grid G.N G.K ∧ s.TestRadius u then
    e.includeFamily F n (h n) (F.vector (⟨z, hz.1⟩, ⟨u, hz.2⟩)) else 0

theorem outside_vector (h : e.ContainsTruncations) (n : ℕ) (z : ↥(grid G.N G.K))
    {u : ℝ} (hu : s.TestRadius u) :
    OutsideVector Δ s.N f (gridCenter G.N z) u (e.family n).span.subtypeₗᵢ
      (e.outside h n z u) := by
  rw [outside, dite_eq_left (And.intro z.property hu)]
  exact e.includeFamily_ae (truncatedFamily s G.N G.K Δ f) n (h n) (z, ⟨u, hu⟩)

/-- Exact comparison of a restricted direction and the full direction. -/
theorem outside_norm (h : e.ContainsTruncations) (n : ℕ) (z : ↥(grid G.N G.K))
    {u : ℝ} (hu : s.TestRadius u) :
    ‖e.test n - e.outside h n z u‖ ^ 2 = s.N ^ (2 * Δ - 3) *
      ∫ x in Metric.closedBall (gridCenter G.N z) u, f x ^ 2 :=
  (e.outside_vector h n z hu).norm_sub_sq (e.testVector n) s.N_pos

/-- Project the reference observation onto the truncated vector. -/
def outsideReadout (h : e.ContainsTruncations) (n : ℕ) (z : Position)
    (u : ℝ) (x : e.Sample n) : ℝ :=
  ⟪e.outside h n z u, e.observation n 0 x⟫

theorem outsideReadout_zero (h : e.ContainsTruncations)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (n : ℕ) (z : ↥(grid G.N G.K)) (hz : z.val.1 = 0) :
    e.outsideReadout h n z 2 = 0 := by
  have hw := (e.outside_vector h n z (.two _)).zero (gridCenter_core G.N_pos z hz) hf
  funext x
  simp [outsideReadout, hw]

/-- Individual coefficient of a test at parameter zero. The weight can
be discontinuous, in particular along the surface of a deleted ball. -/
theorem reference_inner (n : ℕ) {v : (e.family n).span} {g : Point 2 → ℝ}
    (hv : (v.val : Point 2 → ℝ) =ᵐ[volume] fun x => (s.N ^ (3/2 - Δ))⁻¹ * g x)
    (hg : ∀ x, g x ≠ 0 → f x ≠ 0 ∧ ‖x‖ ≤ 3 * s.L) (z : ↥(G.sites n)) :
    ⟪e.site n 0 z, v⟫ = cellWeight ν p (G.sampler n) (3 * s.L) g z.val := by
  rw [inner_of_profiles (L := (e.family n).span.subtypeₗᵢ) (e.signalVectors n 0 z) hv,
    cellWeight]
  have hm : MeasurableSet {x | (G.sampler n).site x = z.val} :=
    (G.sampler n).measurable (measurableSet_singleton _)
  rw [← integral_indicator hm, localVolume, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have ht : timeParameter (signedStep s.h 0) = 0 := by simp [timeParameter, signedStep]
    have hd : specialDenom 0 x = 1 := by simp [specialDenom, sqLength]
    have hs : specialMap 0 x = x := by simp [specialMap, hd]
    simp only [siteProfile, ht, hd, hs, Real.one_rpow, mul_one, Set.indicator, Set.mem_ofPred_eq]
    by_cases hx : g x = 0
    · simp [hx]
    have hd' : G.dose x = s.N ^ (3/2 - Δ) := G.core _ (hg _ hx).1
    rw [hd']
    split
    · have ha := (Real.rpow_pos_of_pos s.N_pos (3/2 - Δ)).ne'
      rw [mul_one, mul_assoc, mul_inv_cancel_left₀ ha]
    · ring
  · intro x hx
    have h : g x = 0 := by
      by_contra hn
      exact hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hg x hn).2))
    simp [Set.indicator, h]

/-- The sampled spin pairing and the noise projection are two summands
in the same observation. -/
theorem reference_readout (n : ℕ) {v : (e.family n).span} {g : Point 2 → ℝ}
    (hv : (v.val : Point 2 → ℝ) =ᵐ[volume] fun x => (s.N ^ (3/2 - Δ))⁻¹ * g x)
    (hg : ∀ x, g x ≠ 0 → f x ≠ 0 ∧ ‖x‖ ≤ 3 * s.L) (hi : Integrable g (localVolume (3 * s.L)))
    (x : e.Sample n) :
    ⟪v, e.observation n 0 x⟫ =
      Sampling.readout ν p (G.sampler n) (3 * s.L) g x.1 + ⟪v, x.2.1⟫ := by
  have hc : (G.sampler n).Cover (3 * s.L) (G.sites n) := G.cover n
  rw [observation, inner_add_right, signal, inner_signal, hc.readout_eq ν p hi]
  simp only [project, e.reference_inner n hv hg]
  rfl

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
