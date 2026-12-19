module

public import StressTensor.Joint.Probe.Product
public import UniqueCFT.Conformal.Magnetic.HeatProbe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A simultaneous spatial and time contraction computes the equal-time
pair reading. Only the inserted stress variable has to be bounded. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join)
open scoped Topology InnerProductSpace
open UniqueCFT.Radial (Ambient)
open Joint.Probe (packet packet_ae)
open UniqueCFT.Diamond.Domain

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {S : Ambient μ}

/-- The spatial window and the one-sided profile can shrink independently. -/
theorem pinches (F : Plane.Profile) (X : Place) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Joint.Pinches (join 0 X)
      (fun n => F.test (Plane.moveTrial X (Plane.pointTrial n)) (k n)) := by
  intro δ hδ
  filter_upwards [HeatField.scale_tendsto.eventually_le_const hδ,
    (HeatField.scale_tendsto.comp hk).eventually_le_const hδ] with n hn hm
  have hu := ((Plane.pointTrial_unit n).test F (k n)).mono (max_le hn hm)
  rw [F.test_move]
  refine ⟨fun y => by rw [GNS.shift_apply]; exact hu.nonneg _, ?_, ?_⟩
  · simp only [GNS.shift_apply]
    rw [integral_sub_right_eq_self (fun y => F.test (Plane.pointTrial n) (k n) y), hu.mass]
  intro y hy
  rw [Function.mem_support, GNS.shift_apply] at hy
  have hb := hu.support hy
  rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← Metric.mem_closedBall] at hb

/-- A common choice of temporal widths suffices for the two legs. -/
theorem diagonal {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {z : ℝ}
    (h : ∀ n, Tendsto (f n) atTop (𝓝 (g n)))
    (hd : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun n => f n (k n)) atTop (𝓝 z)) :
    Tendsto g atTop (𝓝 z) := by
  choose k hk he using fun n => ((eventually_ge_atTop n).and
    (Metric.tendsto_nhds.mp (h n) (1 / ((n : ℝ) + 1)) (by positivity))).exists
  have ht := hd k (tendsto_atTop_mono hk tendsto_id)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε),
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)]
    with n hn hn'
  exact (dist_triangle _ (f n (k n)) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt ((he n).trans hn')) hn).trans_eq (add_halves ε))

theorem packet_limit (hS : Joint.Capped (μ := μ) S) {f : ℕ → Ambient μ} {x : Ambient μ}
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => packet (μ := μ) S (f n)) atTop (𝓝 (packet (μ := μ) S x)) := by
  obtain ⟨B,hB⟩ := hS
  have ht := ((hf.sub_const x).norm.const_mul B)
  rw [sub_self, norm_zero, mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hs : Joint.Capped (μ := μ) S := ⟨B,hB⟩
  filter_upwards [hB, Lp.coeFn_sub (packet (μ := μ) S (f n)) (packet (μ := μ) S x),
    packet_ae hs (f n), packet_ae hs x, Lp.coeFn_sub (f n) x] with ω hω h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, ← mul_sub, h₄, Pi.sub_apply, norm_mul, Real.norm_eq_abs (S ω)]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

theorem packet_inner (hS : Joint.Capped (μ := μ) S) (f g : Ambient μ) :
    ⟪packet (μ := μ) S f,g⟫_ℝ = ∫ ω, S ω * f ω * g ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae hS f] with ω hω
  rw [Real.inner_apply, hω]

theorem layer_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (F : Plane.Profile) (u v : Plane.trials)
    (hS : Joint.Capped (μ := μ) S) :
    Tendsto (fun k => ∫ ω, S ω * ω (F.test u k) * ω (F.test v k) ∂μ.toMeasure) atTop
      (𝓝 (∫ ω, S ω * F.limit hμ u ω * F.limit hμ v ω ∂μ.toMeasure)) := by
  rw [← packet_inner hS]
  refine ((packet_limit hS (F.converges_radial hμ hK u)).inner (𝕜 := ℝ)
    (F.converges_radial hμ hK v)).congr fun k => ?_
  rw [packet_inner hS]
  refine integral_congr_ae ?_
  filter_upwards [Plane.vector_ae hμ (F.test u k), Plane.vector_ae hμ (F.test v k)]
    with ω hu hv
  rw [hu, hv]

end StressTensor.IsingIII.Generation.Readout
end
