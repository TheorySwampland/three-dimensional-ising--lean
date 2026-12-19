module

public import StressTensor.IsingIII.OPE.Buffered.Identification
public import StressTensor.IsingIII.OPE.Buffered.Direction
public import StressTensor.IsingIII.OPE.Buffered.Continuity
public import StressTensor.IsingIII.OPE.Buffered.Compression
import StressTensor.Shear.Fusion.Support
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Domain.TraceTrial
import Mathlib.Tactic.Linarith

/-! Joint norm continuity in spatial center and direction, retaining
the same two exterior heat gaps. The local L² estimate is used only
for insertions inside a fixed cube with positive buffer. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero smooth_join)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

/-- Before projection, the pair at distance r is measurable in the
open cube of radius r. -/
theorem magneticPair_local (x : Point 2) {e : Point 2} (he : radius e = 1) (hr : 0 < r) :
    magneticPair D.data Δ x e r ∈ space (Probe.law μ p) (Metric.ball x r) := by
  rw [magneticPair]
  apply Submodule.smul_mem
  refine Radial.localSpace_mono _ ?_ (Shear.Fusion.pair_local (D := D.data)
    (fun y => (D.coherent y).2) x he (half_pos hr))
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  refine (UniqueCFT.norm_le_euclidean_radius _).trans_lt ?_
  rw [← mul_div_cancel₀ r two_ne_zero]
  exact hy

private theorem local_bound (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ y y' : Place, ∀ e e' : Point 2,
      radius e = 1 → radius e' = 1 →
      dist (join 0 y') (join 0 y) < 2 * (min s t / 4) - r →
        dist (dampedPair D M y' e' s t r) (dampedPair D M y e s t r) ≤
          B * dist (magneticPair D.data Δ (join 0 y') e' r) (magneticPair D.data Δ (join 0 y) e r) := by
  have hd : 2*r < min s t := lt_min hs ht
  obtain ⟨B,hB,hcomp⟩ := segment_lipschitz h p ha ((mul_pos two_pos hr).trans hd)
  refine ⟨B,hB,?_⟩
  intro y y' e e' he he' hnear
  have hl : min s t ≤ |-s - join 0 y 0| := by
    rw [join_zero, sub_zero, abs_neg]
    exact (min_le_left s t).trans (le_abs_self _)
  have hu : min s t ≤ |t - join 0 y 0| := by
    rw [join_zero, sub_zero]
    exact (min_le_right s t).trans (le_abs_self _)
  have hcut : r < 2 * (min s t / 4) := by linarith only [hd]
  have hdist : r + dist (join 0 y') (join 0 y) ≤ 2 * (min s t / 4) :=
    (add_comm _ _).trans_le (lt_sub_iff_add_lt.mp hnear).le
  have h₁ := Radial.localSpace_mono _ (Metric.ball_subset_ball' hdist)
    (magneticPair_local D (join 0 y') he' hr)
  have h₂ := Radial.localSpace_mono _ (Metric.ball_subset_ball hcut.le)
    (magneticPair_local D (join 0 y) he hr)
  rw [dampedPair, dampedPair, dite_eq_left hr, dite_eq_left hr]
  exact hcomp M (join 0 y) (-s) t hl hu _ _ _ _ h₁ h₂

private theorem continuous_of_local_bound {X Y Z W : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace W]
    {S : Set X} {F : X → Y} {g : X → Z} {q : X → W} {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hg : Continuous g) (hq : Continuous q)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist (g y) (g x) < δ →
      dist (F y) (F x) ≤ B * dist (q y) (q x)) :
    ContinuousOn F S := by
  intro x hx
  change Tendsto F (𝓝[S] x) (𝓝 (F x))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := (Metric.tendsto_nhds.mp (hg.tendsto x) _ hδ).filter_mono
    (nhdsWithin_le_nhds (s := S))
  have h₂ := (Metric.tendsto_nhds.mp (hq.tendsto x) _ (div_pos hε hB)).filter_mono
    (nhdsWithin_le_nhds (s := S))
  filter_upwards [self_mem_nhdsWithin, h₁, h₂] with y hy hnear hsmall
  exact (hb x hx y hy hnear).trans_lt ((lt_div_iff₀' hB).mp hsmall)

/-- At every sufficiently small fixed scale the operator varies
continuously in norm on the whole direction sphere. -/
theorem dampedPair_joint (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t) :
    ContinuousOn (fun z : Place × Point 2 => dampedPair D M z.1 z.2 s t r)
      {z | radius z.2 = 1} := by
  obtain ⟨B,hB,hcomp⟩ := local_bound D M hr hs ht
  have hc : Continuous (fun z : Place × Point 2 => join 0 z.1) :=
    (smooth_join 0).continuous.comp continuous_fst
  have hpair : Continuous (fun z : Place × Point 2 =>
      magneticPair D.data Δ (join 0 z.1) z.2 r) :=
    (magneticPair_joint D hr).comp (f := fun z : Place × Point 2 => (join 0 z.1,z.2))
      (hc.prodMk continuous_snd)
  have hcut : r < 2 * (min s t / 4) := by linarith only [lt_min hs ht]
  refine continuous_of_local_bound (S := {z : Place × Point 2 | radius z.2 = 1})
    (F := fun z => dampedPair D M z.1 z.2 s t r)
    hB (sub_pos.mpr hcut) hc hpair ?_
  intro z hz w hw
  exact hcomp z.1 w.1 z.2 w.2 hz hw

/-- Norm continuity on the entire direction sphere at fixed center. -/
theorem dampedPair_continuous (y : Place) (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t) :
    ContinuousOn (fun e : Point 2 => dampedPair D M y e s t r) {e | radius e = 1} :=
  (dampedPair_joint D M hr hs ht).comp (f := fun e => (y,e))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ he => he)

end StressTensor.IsingIII.OPE.Buffered
end
