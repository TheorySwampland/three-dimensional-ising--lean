module

public import StressTensor.IsingIII.EvenPair.Sensor.Replacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From approximate lattice proxies to one local continuum representative.
First fix a single exterior cylinder. Duality then selects a common vector
for all real tests supported in the upper exterior. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.Transfer UniqueCFT.Entropy.Transfer UniqueCFT.Mixing
open UniqueCFT.Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z w : ℂ} {t K L : ℝ} {F G : ℕ → SpinConfiguration → ℝ} {T : ℕ → Finset Site}
    {Z : Realization ν p a μ} {v u : Lp ℝ 2 μ.toMeasure}

private theorem unit_direction (ht : 0 < t) (hz : 100*t < dist z w)
    (h : ApproxProxy ν (fun n => Disk.inside a z t n ∪ Disk.inside a w t n)
      (fun n i => Disk.outside a z t n i ∧ Disk.outside a w t n i) F 1)
    (hf : Samples Z F v) (hg : Samples Z G u)
    (hs : ∀ n, ∀ j ∈ T n, latticePoint (a n) j ∈ farAbove z t ∩ farAbove w t)
    (lg : ∀ n, SpinLocal (T n) (G n)) (bg : ∀ n τ, |G n τ| ≤ 1) :
    Direction (lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure) 1 v u := by
  have htend := hf.pairing hg
  obtain ⟨_, U, hU, he⟩ := hg
  apply Direction.moving_unit hU
  intro δ hδ
  have hd : 0 < δ / 3 := by positivity
  have h₁ : ∀ᶠ n in atTop, ∀ j ∈ T n, Disk.outside a z t n j ∧ Disk.outside a w t n j := by
    filter_upwards [Z.limit.1.2.eventually_le_const ht] with n hn j hj
    exact ⟨(Disk.far_le (Z.limit.1.1 n) hn (hs n j hj).1).1,
      (Disk.far_le (Z.limit.1.1 n) hn (hs n j hj).2).1⟩
  obtain ⟨W, lw, bw, hp⟩ := h.unit_tests hd h₁ lg bg
  have hb := pair_witness Z ht hz lw lg hs bw bg he hd
  filter_upwards [Metric.tendsto_nhds.mp htend _ hd, hp, hb] with n hn h₁ h₂
  obtain ⟨b, hN, bn, bt⟩ := h₂
  refine ⟨b, hN, bn, ?_⟩
  rw [Real.dist_eq] at hn
  rw [abs_le] at h₁ bt ⊢
  rw [abs_lt] at hn
  constructor <;> linarith only [h₁, bt, hn]

private theorem direction (ht : 0 < t) (hz : 100*t < dist z w)
    (h : ApproxProxy ν (fun n => Disk.inside a z t n ∪ Disk.inside a w t n)
      (fun n i => Disk.outside a z t n i ∧ Disk.outside a w t n i) F K)
    (hf : Samples Z F v) (hg : Samples Z G u)
    (hs : ∀ n, ∀ j ∈ T n, latticePoint (a n) j ∈ farAbove z t ∩ farAbove w t)
    (lg : ∀ n, SpinLocal (T n) (G n)) (bg : ∀ n τ, |G n τ| ≤ L) (hk : 0 < K) :
    Direction (lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure) K v u := by
  have hl : 0 < |L| + 1 := by positivity
  apply Direction.of_normalized hk hl
  exact unit_direction ht hz (h.normalize hk) (hf.normalize _) (hg.normalize _) hs
    (fun n σ τ he => congrArg ((|L| + 1)⁻¹ * ·) (lg n σ τ he))
    (fun n τ => normalize_le hl ((bg n τ).trans
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))))

/-- The norm of the representative is bounded by the lattice proxy bound,
uniformly over all exterior readings. -/
theorem representative (ht : 0 < t) (hz : 100*t < dist z w)
    (h : ApproxProxy ν (fun n => Disk.inside a z t n ∪ Disk.inside a w t n)
      (fun n i => Disk.outside a z t n i ∧ Disk.outside a w t n i) F K)
    (hf : Samples Z F v) (hk : 0 < K) :
    ∃ b ∈ lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure, ‖b‖ ≤ K ∧
      ∀ x ∈ lpMeas ℝ ℝ (localField (farAbove z t ∩ farAbove w t)) 2 μ.toMeasure,
        ⟪b,x⟫ = ⟪v,x⟫ := by
  have : Fact (localField (proxyBall z t ∪ proxyBall w t) ≤
      (inferInstance : MeasurableSpace TemperedField)) := ⟨localField_le _⟩
  refine directional_representative hk.le (local_cylinder_dense μ _) ?_
  rintro x ⟨k, f, B, C, h₁, h₂, h₃, h₄⟩
  obtain ⟨T, G, U, hs, lg, bg, hu, he⟩ := Z.cylinder f h₁ h₂ h₃ h₄
  exact direction ht hz h hf (G := G) ⟨fun n => Reads.measurable (lg n), U, hu, he⟩ hs lg bg hk

end StressTensor.IsingIII.EvenPair.Sensor
end
