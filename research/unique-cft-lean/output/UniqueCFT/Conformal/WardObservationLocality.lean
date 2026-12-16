module

public import UniqueCFT.Conformal.WardObservationBoundary
public import UniqueCFT.Lattice.Observation.CellDecay
public import UniqueCFT.Observation.MaskSpaceJoint

/-! From local cell observations to the support, symmetry and conditional
independence hypotheses of the spatial mixing argument. The exterior
strip and all test truncations are handled by the actual global report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling Mixing

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report) {C : ℝ}

/-- Corrected increment at the physical grid position. -/
abbrev increment (D : e.Logs) (n : ℕ) (z : ↥(grid G.N G.K)) : e.Sample n → ℝ :=
  ((D n).contrast (timeParameter s.h)).correctedIncrement z

/-- Information required only at a nonfrozen cell. In particular the
projection on the local noise can be verified on the local report space. -/
structure LocalCell (D : e.Logs) (n : ℕ) (z : ↥(grid G.N G.K)) : Prop where
  spins : Reads (G.sampler n) (cellWindow G.N G.M z)
    (noiseMean (e.noiseMeasure n) (e.increment D n z))
  noise : ∃ hw : StableMask (e.family n).span (cellWindow G.N G.M z),
    e.LocalNoise hw (e.increment D n z)
  even : SpinEven (noiseMean (e.noiseMeasure n) (e.increment D n z))
  odd : z.val.2 ∈ ordinary G.N G.M z.val.1 →
    ∃ j, ∀ σ, noiseMean (e.noiseMeasure n) (e.increment D n z)
      (σ ∘ siteReflection ((G.sampler n).site (gridCenter G.N z)) j) =
        -noiseMean (e.noiseMeasure n) (e.increment D n z) σ

variable {D : e.Logs}

/-- All three noise independence conclusions follow without assuming any
independence among the cell increments themselves. -/
theorem locality (ht : e.ContainsTruncations) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2)
    (hM : 4 * G.M ≤ G.N) (hL : 1 < s.L) (hd : e.ExactMaskModel D)
    (n : ℕ) (hc : ∀ z : ↥(grid G.N G.K), z.val ∉ frozen G.N G.M G.K → e.LocalCell D n z) :
    ((D n).contrast (timeParameter s.h)).Locality s (G.sampler n) (e.noiseMeasure n)
      (e.readout n ∘ e.observation n 0) (e.outsideReadout ht n) C := by
  have hthin : 2 * s.ratio < 1 := by
    have h : 4 * s.M ≤ s.N := by rw [G.mesh, G.width]; exact_mod_cast hM
    rw [Scale.ratio, ← mul_div_assoc, div_lt_iff₀ s.N_pos, one_mul]
    linarith [s.M_pos]
  refine ⟨e.central_reads hf n, e.central_even hf n,
    hd.boundary_reads n, hd.boundary_indep hf hM hL n,
    fun z hz => (hc z hz).spins, fun z hz => (hc z hz).even, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hc z (near_not_frozen hz (Near.refl _ _))).odd hz
  · intro z _ _ u hu _ hu1
    exact e.shell_reads ht hf n z hu hu1
  · intro z hz hz0 u hu _ hu1
    obtain ⟨hw, hnoise⟩ := (hc z hz).noise
    apply e.indep_shell ht hw z hu hu1 _ hnoise
    rw [cellWindow, window_eq_closedBall G.mesh G.width z.val, hz0, Nat.zero_sub,
      layerRadius, pow_zero, one_mul]
    exact Metric.closedBall_subset_closedBall hu.1
  · intro z hz hz0
    obtain ⟨hw, hnoise⟩ := (hc z hz).noise
    exact e.indep_reference hw (zero_on_outer (G := G) hf hthin z hz0) hnoise

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
