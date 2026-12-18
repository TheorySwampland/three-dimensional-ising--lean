module

public import StressTensor.Affine.Amplified.Volume
public import StressTensor.Affine.Signal

/-! The two replicas in the exponential overlap are sampled directly
from the physical critical prior, including the unused stencil halo.
Only the sites reported in D contribute to the volume bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Amplified

open QFTModel.Ising3D MeasureTheory ProbabilityTheory UniqueCFT
open UniqueCFT.Observation UniqueCFT.Entropy UniqueCFT.Transfer
open scoped RealInnerProductSpace

variable (D : Finset Site) (b : Site → ℝ)

/-- Select exactly the measured sites in the full stencil pattern. -/
def sensor (i : ↥D) : ↥(stencil D) := ⟨i.val, mem_stencil D i.property⟩

theorem sensor_injective : Function.Injective (sensor D) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : ↥(stencil D) => y.val) h)

def basis (i : ↥D) : Space D := EuclideanSpace.single i (b i.val)

theorem basis_orthogonal : Signal.Orthogonal (basis D b) := by
  intro i j h
  simp [basis, EuclideanSpace.inner_single_left, h]

theorem basis_norm (i : ↥D) : ‖basis D b i‖ ^ 2 = b i.val ^ 2 := by
  rw [basis, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

theorem signal_linear :
    Signal.linear (basis D b) (Gibbs.spin (sensor D)) = signal D b := by
  funext ω
  ext i
  let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : ↥D => ℝ) i
  change π (∑ j, Gibbs.spin (sensor D) j ω • basis D b j) = (signal D b ω) i
  rw [map_sum, Finset.sum_eq_single i]
  · change (Gibbs.spin (sensor D) i ω • basis D b i) i = _
    simp only [basis, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, signal, record,
      rawSignal, WithLp.ofLp_toLp]
    have he : spinValue (Mixing.extendSpin (stencil D) ω) i.val = Gibbs.spin (sensor D) i ω := by
      rw [spinValue, Mixing.extendSpin, dite_eq_left (mem_stencil D i.property)]
      rfl
    rw [he, mul_comm]
  · intro j _ hj
    change (Gibbs.spin (sensor D) j ω • basis D b j) i = 0
    simp [basis, Ne.symm hj]
  · simp

theorem prior_eq (ν : CriticalState) :
    (fun ρ : State D => ν.val.toMeasure.real {σ | ∀ i : ↥(stencil D), σ i.val = ρ i}) =
      prior ν D := by
  funext ρ
  have h : {σ : SpinConfiguration | ∀ i : ↥(stencil D), σ i.val = ρ i} = cylinder ρ := by
    ext σ
    exact ⟨fun hs => funext hs, fun hs i => congrFun (show readPattern _ σ = ρ from hs) i⟩
  rw [h]
  rfl

theorem density_bound (ν : CriticalState) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ), (D.card : ℝ) ≤ M ^ 3 * s ^ 3 →
        (∀ i ∈ D, b i ^ 2 ≤ d / Overlap.varianceScale ν s) →
        RpowBound (stdGaussian (Space D))
          (Mixture.density (prior ν D) (fun ω => t • signal D b ω)) 2 (Real.exp (K * M ^ 6)) := by
  obtain ⟨K, hK, h⟩ := marginal_bound ν hd t
  refine ⟨K, hK, ?_⟩
  intro s M hs hM D b hv hw
  have hcard : (Fintype.card ↥D : ℝ) ≤ M ^ 3 * s ^ 3 := by simpa using hv
  have hr := h s M hs hM (sensor D) (sensor_injective D) hcard (basis D b) (basis_orthogonal D b)
    (fun i => by rw [basis_norm]; exact hw i.val i.property)
  rw [signal_linear, prior_eq D ν] at hr
  exact hr

/-- Amplification by any fixed C > 0, uniform over the real scale,
window, signed site weights and sparse choices of sites. -/
theorem exists_grid_bound (ν : CriticalState) {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s M : ℝ), 1 ≤ s → 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ), (D.card : ℝ) ≤ M ^ 3 * s ^ 3 →
        (∀ i ∈ D, b i ^ 2 ≤ d / Overlap.varianceScale ν s) →
        (∑ i, ∑ j, prior ν D i * prior ν D j *
          Real.exp (C * ⟪signal D b i, signal D b j⟫)) ≤ Real.exp (K * M ^ 6) := by
  obtain ⟨K, hK, h⟩ := density_bound ν hd (Real.sqrt C)
  refine ⟨K, hK, ?_⟩
  intro s M hs hM D b hv hw
  have hr := (h s M hs hM D b hv hw).integral_le
  simpa only [Real.rpow_two, sq, Mixture.integral_density_mul_smul,
    Real.mul_self_sqrt hC.le] using hr

end StressTensor.Affine.Amplified
end
