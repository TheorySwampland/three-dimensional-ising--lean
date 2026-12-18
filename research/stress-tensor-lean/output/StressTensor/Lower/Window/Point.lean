module

public import StressTensor.Lower.Window.Product
public import StressTensor.Lower.Detection
public import StressTensor.Joint.Spin
import StressTensor.Kernel.Geometry
import NonzeroQFT.Magnetization
import Mathlib.Data.Matrix.Basis

/-! Test a single microscopic stress at a moving site against two fixed
exterior magnetic windows. Conditional prediction is exact before passage
to the limit. Only the one-slot stress limit is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Window

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open StressTensor.Joint
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {Δ ρ : ℝ} {f g : RealTest}
    {L : ℝ → ℝ × ℝ} {B : Insertion μ} {x : Point 2} {o : ℕ → Site}

theorem linear_of_stress (w : Realization ν p a μ) (h : StressAt ν p μ L B) : Linear B :=
  linear_of_single (L := L) w (h w)

/-- The polarization may vary with the position. -/
theorem moving_pull (w : Realization ν p a μ) (h : StressAt ν p μ L B)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hρ : 0 < ρ)
    {A : ℕ → Tensor} {M : Tensor}
    (ha : ∀ i k, Tendsto (fun j => A j i k) atTop (𝓝 (M i k))) :
    Tendsto (fun j => pull w j ρ (stress_local (L (a j)⁻¹) (a j) (o j) (A j)))
      atTop (𝓝 (bulkMap μ (B x ρ M))) := by
  choose T hT using fun j => linear_pull w j ρ (o j) (L (a j)⁻¹)
  obtain ⟨U,hU⟩ := linear_of_stress w h x ρ hρ
  let V := (bulkMap μ).toLinearMap.comp U
  have ht (N : Tensor) : Tendsto (fun j => T j N) atTop (𝓝 (V N)) := by
    have hh := h w x o ho ρ hρ N
    rw [hU] at hh
    exact hh.congr (fun j => hT j N)
  have he (Y : Tensor →ₗ[ℝ] Lp ℝ 2 (law μ)) (N : Tensor) :
      Y N = ∑ i, ∑ k, N i k • Y (Matrix.single i k 1) := by
    conv => lhs; rw [Matrix.matrix_eq_sum_single N]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hU]
  change Tendsto _ _ (𝓝 (V M))
  simp only [hT]
  rw [he V M,show (fun j => T j (A j)) =
    (fun j => ∑ i, ∑ k, A j i k • T j (Matrix.single i k 1)) from
      funext (fun j => he (T j) (A j))]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    (ha i k).smul (ht (Matrix.single i k 1))

theorem outer_local (ha : IsVanishingMesh a) (z : ℝ → NormalizationFactor)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hρ : 0 < ρ)
    (hf : HasCompactSupport ⇑f) (he : ∀ y ∈ tsupport ⇑f, ρ < ‖y - x‖) :
    ∀ᶠ j in atTop, SpinLocal (Kernel.outer a o ρ j)
      (fun σ => (z (a j) : ℝ) * rawMagnetization (a j) σ f) := by
  have hs : tsupport ⇑f ⊆ {y | ρ < dist y x} := by
    intro y hy
    simpa only [Set.mem_ofPred_eq,dist_eq_norm] using he y hy
  filter_upwards [Kernel.covers_outer ha ho hρ _ hf.isCompact hs] with j hj
  intro σ τ h
  apply congrArg ((z (a j) : ℝ) * ·)
  have hr (s : SpinConfiguration) : rawMagnetization (a j) s f =
      ∑' y, a j ^ 3 * spinValue s y * f (latticePoint (a j) y) :=
    rawMagnetization_apply_eq_tsum (ha.1 j) s f
  rw [hr, hr]
  apply tsum_congr
  intro y
  by_cases hz : f (latticePoint (a j) y) = 0
  · simp only [hz,mul_zero]
  simp only [spinValue,h y (hj y (subset_tsupport _ hz))]

def reading (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (b : ℝ) (o : Site) (A : Tensor) (f g : RealTest) : ℝ :=
  ∫ σ, stress (L b⁻¹) b o A σ * probes z b f g σ ∂ν.val.toMeasure

theorem moving_reading (w : Realization ν p a μ) (h : StressAt ν p μ L B) (hm : Magnetic μ Δ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x)) (hρ : 0 < ρ)
    {A : ℕ → Tensor} {M : Tensor}
    (ha : ∀ i k, Tendsto (fun j => A j i k) atTop (𝓝 (M i k)))
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (h₁ : ∀ y ∈ tsupport ⇑f, ρ < ‖y - x‖) (h₂ : ∀ y ∈ tsupport ⇑g, ρ < ‖y - x‖) :
    Tendsto (fun j => reading ν z L (a j) (o j) (A j) f g) atTop
      (𝓝 ((probeScale η p)^2 * pairing (B x ρ M) f g)) := by
  obtain ⟨u,hu,ht⟩ := physical_pair w hm hl hn hf hg
  have he := (moving_pull w h ho hρ ha).inner (𝕜 := ℝ) ht
  rw [LinearIsometry.inner_map_map,real_inner_smul_right,hm.vector_pair] at he
  refine he.congr' ?_
  filter_upwards [hu,outer_local w.limit.1 z ho hρ hf h₁,outer_local w.limit.1 z ho hρ hg h₂,
    layer_large w.limit.1 hρ] with j hj hfj hgj hs
  have huj : SpinLocal (Kernel.outer a o ρ j) (probes z (a j) f g) := by
    intro σ τ hστ
    exact congrArg₂ (· * ·) (hfj σ τ hστ) (hgj σ τ hστ)
  let hf' := stress_local (L (a j)⁻¹) (a j) (o j) (A j)
  exact (inner_of_sample (w.measure j)
    (Reads.measurable (forecast_local ν (layer ρ (a j)) (o j) _)) (Reads.measurable huj)
    (pull_ae w j ρ hf') hj).trans (replace_one ν hs hf' huj
      (fun _ hy => (Kernel.mem_outer.mp hy).2))

end StressTensor.Lower.Window
end
