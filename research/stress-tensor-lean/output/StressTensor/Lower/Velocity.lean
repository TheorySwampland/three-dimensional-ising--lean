module

public import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! A compact solenoidal velocity obtained by differentiating a cutoff
stream function in the first two coordinates. Its strain vanishes on
the two regions of rigid motion, including the inner translation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- Unit longitudinal direction of the separated pair. -/
def axis : Point 2 := Pi.single 0 1

/-- Velocity for testing the translation charge at spatial scale R. -/
structure Velocity (R : ℝ) (v : Fin 3 → RealTest) : Prop where
  compact : IsCompactFamily v
  solenoidal : divergence v = 0
  inner : ∀ x : Point 2, ‖x‖ < 3 * R → ∀ i, v i x = axis i
  outer : ∀ x : Point 2, 6 * R < ‖x‖ → ∀ i, v i x = 0

variable {R : ℝ} {v : Fin 3 → RealTest}

theorem Velocity.traceless (hv : Velocity R v) (x : Point 2) : (strain v x).trace = 0 := by
  rw [Ward.trace_strain, hv.solenoidal]
  rfl

private theorem strain_flat {x : Point 2} {a : Point 2}
    (h : ∀ᶠ y in 𝓝 x, ∀ i, v i y = a i) : strain v x = 0 := by
  have hz (i : Fin 3) : fderiv ℝ (v i) x = 0 := by
    have he : (v i : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => a i := h.mono fun _ he => he i
    rw [he.fderiv_eq, fderiv_const_apply]
  ext i j
  simp only [strain, Matrix.of_apply, Ward.partial_apply, hz, zero_apply,
    add_zero, zero_div, Matrix.zero_apply]

theorem Velocity.ring (hv : Velocity R v) {x : Point 2} (hx : x ∈ tsupport (strain v)) :
    3 * R ≤ ‖x‖ ∧ ‖x‖ ≤ 6 * R := by
  have hs : Function.support (strain v) ⊆ {y | 3 * R ≤ ‖y‖ ∧ ‖y‖ ≤ 6 * R} := by
    intro y hy
    constructor
    · apply le_of_not_gt
      intro h
      exact hy (strain_flat (a := axis) ((continuous_norm.tendsto y).eventually_lt_const h
        |>.mono fun z hz => hv.inner z hz))
    · apply le_of_not_gt
      intro h
      exact hy (strain_flat (a := 0) ((continuous_norm.tendsto y).eventually_const_lt h
        |>.mono fun z hz => hv.outer z hz))
  exact closure_minimal hs ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)) hx

private theorem second_partial (f : RealTest) (x : Point 2) (i j : Fin 3) :
    partialTest i (partialTest j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (f.smooth ⊤).fderiv_right (by simp)
  have hd := hdf.differentiable (by simp) x
  have h := (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (Pi.single j 1 : Point 2) x)).fderiv
  rw [Ward.partial_apply, show (partialTest j f : Point 2 → ℝ) = _
    from funext (Ward.partial_apply j f)]
  erw [h]
  simp

theorem partial_commute (f : RealTest) (x : Point 2) (i j : Fin 3) :
    partialTest i (partialTest j f) x = partialTest j (partialTest i f) x := by
  rw [second_partial, second_partial]
  exact (f.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by simp) _ _

def curl (ψ : RealTest) : Fin 3 → RealTest := ![partialTest 1 ψ, -partialTest 0 ψ, 0]

theorem curl_solenoidal (ψ : RealTest) : divergence (curl ψ) = 0 := by
  ext x
  rw [divergence, Fin.sum_univ_three]
  have hneg (f : RealTest) : partialTest 1 (-f) = -partialTest 1 f := by
    simp only [partialTest, map_neg]
  have hz : partialTest 2 0 = 0 := by simp [partialTest]
  change partialTest 0 (partialTest 1 ψ) x + partialTest 1 (-partialTest 0 ψ) x +
    partialTest 2 0 x = 0
  rw [hneg, hz, partial_commute]
  simp

private theorem curl_inner {ψ : RealTest} {x : Point 2}
    (h : (ψ : Point 2 → ℝ) =ᶠ[𝓝 x] fun y => y 1) : ∀ i, curl ψ i x = axis i := by
  have he (i : Fin 3) : partialTest i ψ x = (Pi.single i 1 : Point 2) 1 := by
    rw [Ward.partial_apply, h.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℝ) 1 x).fderiv]
    rfl
  intro i
  fin_cases i <;> simp [curl, axis, he]

private theorem curl_outer {ψ : RealTest} {x : Point 2}
    (h : (ψ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => 0) : ∀ i, curl ψ i x = 0 := by
  have he (i : Fin 3) : partialTest i ψ x = 0 := by
    rw [Ward.partial_apply, h.fderiv_eq, fderiv_const_apply, zero_apply]
  intro i
  fin_cases i <;> simp [curl, he]

theorem exists_velocity (hR : 0 < R) : ∃ v, Velocity R v := by
  let b : ContDiffBump (0 : Point 2) := ⟨3 * R, 6 * R, by positivity, by linarith⟩
  let φ : Point 2 → ℝ := fun x => x 1 * b x
  have hc : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hd : ContDiff ℝ ∞ φ := (contDiff_apply ℝ _ 1).mul b.contDiff
  let ψ : RealTest := hc.toSchwartzMap hd
  refine ⟨curl ψ, ?_, curl_solenoidal ψ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Ward.partial_compact 1 (f := ψ) hc
    · exact (Ward.partial_compact 0 (f := ψ) hc).neg
    · exact HasCompactSupport.zero
  · intro x hx
    apply curl_inner
    filter_upwards [(continuous_norm.tendsto x).eventually_lt_const hx] with y hy
    change y 1 * b y = y 1
    rw [b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right]
      using hy.le), mul_one]
  · intro x hx
    apply curl_outer
    filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx] with y hy
    change y 1 * b y = 0
    have hy' : y ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball, dist_zero_right]
      exact hy.not_gt
    rw [Function.notMem_support.mp hy', mul_zero]

end StressTensor.Lower
end
