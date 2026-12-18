module

public import StressTensor.Experiment.Centered
public import StressTensor.Lower.Radial.Main
public import StressTensor.Lower.Radial.Detector
public import StressTensor.Lower.Radial.Scales

/-! The same physical affine reading supplies the strain test and both
scalar calibration probes. Local finite order follows from pointwise
convergence on separated tests for the original two-scale filter. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open Filter QFTInfra.Foundation UniqueCFT.Radial Metric
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Experiment (reading Separated Converges)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {η μ : FieldLaw} {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    {Δ c β κ ω : ℝ} {hμ : IsSubsequentialScalingLimit ν p a η}
    {f : Fin 2 → RealTest} {K : Set (Point 2)} {j : Unit.Channel}

/-- Pointwise input from the separated affine experiments. -/
def OnSeparated (ν : CriticalState) (z : ℝ → NormalizationFactor) : Prop :=
  ∀ (H : Point 2 → Tensor) (f : Fin 2 → RealTest),
    IsTensorTest H → IsCompactFamily f → Separated H f →
    Converges ν z (Ward.project H) f (reading ν z 2 H f)

theorem experiment_local (hs : OnSeparated ν z) (hf : IsCompactFamily f) (hK : IsCompact K)
    (hd : ∀ x ∈ K, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y) :
    ∃ N, Local (fun H => reading ν z 2 H f) K N := by
  apply affine_limit (ν := ν) (ω := 1/2) (z := z) hf hK
  intro H hH
  have he : Separated H f := fun x hx => hd x (hH.support hx)
  have ht := hs H f hH.smooth hf he 1 (1/2) one_pos (by norm_num) (by norm_num)
  refine ht.congr' (eventually_curry_iff.mpr (Eventually.of_forall fun h => ?_))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact Experiment.sweep_eq ν z (Ward.project H) f (1/2) h hb

theorem experiment_regular (hs : OnSeparated ν z) : Regular (reading ν z) := by
  intro R f g v hp hv
  refine experiment_local hs hp.compact (compact_region R hv) ?_
  intro x hx i y hy he
  have hh := clear_region hp hv x hx i y hy
  rw [he,sub_self,norm_zero] at hh
  exact hh.not_ge hp.positive.le

theorem detector_local (hs : OnSeparated ν z) {Y : Insertion η}
    (B : Probe.Detector Y j) :
    ∃ N, Local (fun H => reading ν z 2 H B.f) (closedBall 0 (1/4)) N := by
  refine experiment_local hs B.family (isCompact_closedBall _ _) ?_
  intro x hx i y hy he
  rw [mem_closedBall,dist_zero_right,he] at hx
  linarith only [hx,B.outer i y hy]

variable (hcf : IsConformalField η Δ) (Q : Native.Shape hμ)
    (V : Point 2 → ℝ → Ambient η)

theorem experiment_reads (hw : IsMagneticCFTLimit ν z μ W Δ)
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q (reading ν z) (Joint.probeScale μ p))
    (hm : PairSimilarity Δ (reading ν z)) (hs : OnSeparated ν z)
    (ht : SeparatedWard μ (reading ν z)) :
    Reads ((Q.point hcf).data V).stress :=
  reads_of_witness hcf Q V hw hu hm (experiment_regular hs) ht

theorem experiment_detector
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q (reading ν z) c)
    (hm : PairSimilarity Δ (reading ν z)) (hs : OnSeparated ν z)
    (B : Probe.Detector ((Q.point hcf).data V).stress j)
    (hp : ∀ i x, 0 ≤ B.f i x)
    (hd : Disjoint (tsupport ⇑(B.f 0)) (tsupport ⇑(B.f 1))) :
    reading ν z 2 B.H B.f = c^2 * B.value := by
  obtain ⟨_,ho⟩ := detector_local hs B
  exact detector hcf Q V hu hm B hp hd ho

theorem experiment_coarse
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q (reading ν z) c)
    (hm : PairSimilarity Δ (reading ν z)) (hs : OnSeparated ν z)
    (hc : Experiment.Centered ν z β κ) (hω : 0 < ω) (hw : ω < 1)
    (B : Probe.Detector ((Q.point hcf).data V).stress j)
    (hp : ∀ i x, 0 ≤ B.f i x)
    (hd : Disjoint (tsupport ⇑(B.f 0)) (tsupport ⇑(B.f 1))) :
    Affine.WindowComparison (Affine.X ν z B.ρ B.f j.polarization) β κ ∧
    Affine.CoarseLimit (Affine.X ν z B.ρ B.f j.polarization) ω (c^2 * B.value) := by
  refine ⟨hc.compare _ _ _ B.inner B.family B.outer,?_⟩
  rw [← experiment_detector hcf Q V hu hm hs B hp hd]
  exact hc.coarse B.inner B.family B.outer (polarization_trace j) hω hw

end StressTensor.Lower.Radial
end
