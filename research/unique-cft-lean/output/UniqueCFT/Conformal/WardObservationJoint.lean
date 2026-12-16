module

public import UniqueCFT.Conformal.WardObservationChart
public import UniqueCFT.Conformal.ObservationBoundChartJoint

/-! The projected local likelihoods yield the entire spatial input of
the table theorem. Only the exact evaluations at the two corrected chart
parameters are needed, one for every deterministic mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {hg : G.ChartBounds} {n : ℕ} {c : G.CellIndex}

namespace Report

variable {e : G.Report} {D : e.Logs} {U : hg.localSpace n c →ₗᵢ[ℝ] (e.family n).span}

/-- The local signal and the local noises are projected from the same
global observation. Neither a covariance bound nor independence of
different cell likelihoods enters this reduction. -/
theorem ReadsLocal.localCell (h : e.ReadsLocal D hg n c U)
    (k : StableMask (e.family n).span (G.chartWindow c))
    (hk : ∀ y w, readProjection U (k.select y w) = readProjection U y)
    (ha : ∀ σ, readProjection U (e.signal n 0 (pattern (G.sites n) σ)) =
      hg.localSignal n c 0 (pattern (G.sites n) σ)) :
    e.LocalCell D n c := by
  let J (S : Finset G.CellIndex) (x : hg.localSpace n c × hg.localSpace n c) :=
    Mixture.logContrast (mass ν (G.sites n)) (hg.localSignal n c 3) (hg.localSignal n c 4)
      ((hg.local_stable n c S).select x.1 x.2)
  have hm (S) : Measurable (J S) := by
    have hd (j : Fin 5) : Measurable (hg.localDensity n c j) :=
      (Mixture.continuous_density _ _).measurable
    exact ((hd 3).log.sub (hd 4).log).comp
      (hg.local_stable n c S).measurePreserving_select.measurable
  have hc := e.projected_increment (D := D) (z := c) U k hk
    (fun σ => hg.localSignal n c 0 (pattern (G.sites n) σ))
    (fun σ => (ha σ).symm) J hm h
  exact ⟨hc.1, ⟨k, hc.2⟩, h.even, h.odd⟩

end Report

namespace ChartBounds

variable {I : Type} [Finite I] {F : SpatialFamily (volume : Measure (Point 2)) I}
    {D : (hg.jointReport F).Logs}

theorem joint_localCell
    (h : (hg.jointReport F).ReadsLocal D hg n c (hg.localInclusion F n c)) :
    (hg.jointReport F).LocalCell D n c :=
  h.localCell (hg.joint_window F n c) (hg.localReadout_window F n c)
    (hg.localReadout_signal F n c)

/-- The common finite family can carry every dyadic truncation
simultaneously, with no increase of the analytic constants. -/
theorem contains_truncations (hg : G.ChartBounds) :
    (hg.jointReport (truncatedFamily s G.N G.K Δ f)).ContainsTruncations :=
  hg.contains_extra _

/-- Full spatial certificate on the actual aligned Gaussian report. -/
theorem joint_locality (ht : (hg.jointReport F).ContainsTruncations)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) (hL : 1 < s.L) (hd : (hg.jointReport F).ExactMaskModel D)
    (hlocal : ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K →
      (hg.jointReport F).ReadsLocal D hg n c (hg.localInclusion F n c)) (C : ℝ) :
    ((D n).contrast (timeParameter s.h)).Locality s (G.sampler n) ((hg.jointReport F).noiseMeasure n)
      ((hg.jointReport F).readout n ∘ (hg.jointReport F).observation n 0)
      ((hg.jointReport F).outsideReadout ht n) C :=
  (hg.jointReport F).locality ht hf hg.thin hL hd n fun c hc => joint_localCell (hlocal c hc)

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
