module

public import UniqueCFT.Conformal.Tube.Ordered
public import UniqueCFT.Conformal.Tube.Velocity
public import UniqueCFT.Conformal.WardPatch

/-! The Wick-rotated vector field and its scalar term carry the same
factor i/2. Differentiation of the Wick equality is local on the chamber
of strictly increasing positive times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {K : CorrelationKernel} {x : Config 2 n}

/-- The real-time vector restricted to the Euclidean slice is i/2 times
the Wick rotation of the Euclidean time conformal vector. -/
theorem wick_velocity (x : Config 2 n) :
    (∑ i, ∑ j, velocity (wickRotate x i) j • cbasis i j) =
      (Complex.I / 2) • wickRotate (fun i => wardVector (Pi.single 0 1) (x i)) := by
  funext i j
  simp only [cbasis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_apply]
  simp [Pi.single_apply, ite_apply]
  fin_cases j <;>
    simp [velocity, wickRotate, wardVector, sqLength, dotProduct, Fin.sum_univ_three,
      Pi.single_apply] <;> ring_nf
  simp [Complex.I_sq]
  ring

/-- Joint derivative on the Wick slice, evaluated along an arbitrary
real velocity field at the configuration. -/
theorem wick_derivative (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hK : ContDiffOn ℝ ∞ (K n) {y | Function.Injective y})
    (he : Set.EqOn (fun y => F (wickRotate y)) (fun y => (K n y : ℂ))
      (orderedPositiveTimeRegion 2 n)) (hx : x ∈ orderedPositiveTimeRegion 2 n)
    (v : Config 2 n) :
    fderiv ℂ F (wickRotate x) (wickRotate v) = (fderiv ℝ (K n) x v : ℂ) := by
  have hd := hF.differentiableAt
    ((isOpen_tube n).mem_nhds (IsingI.wickRotate_mem_forwardTube hx))
  have hk := (hK.contDiffAt
    ((isOpen_distinct_config n).mem_nhds (ordered_injective hx))).differentiableAt (by simp)
  have h₁ := (hd.hasFDerivAt.restrictScalars ℝ).comp x (wickLinear n).hasFDerivAt
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp x hk.hasFDerivAt
  have heq : F ∘ (wickLinear n) =ᶠ[𝓝 x] Complex.ofRealCLM ∘ (K n) := by
    filter_upwards [(ordered_open n).mem_nhds hx] with y hy using he hy
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq heq)) v

/-- Wick rotation conjugates the two Ward operators, including the factor
of two in the real-time convention. -/
theorem wick_residual (Δ : ℝ) (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hK : ContDiffOn ℝ ∞ (K n) {y | Function.Injective y})
    (he : Set.EqOn (fun y => F (wickRotate y)) (fun y => (K n y : ℂ))
      (orderedPositiveTimeRegion 2 n)) (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    residual Δ F (wickRotate x) = (Complex.I / 2) * (timeWardResidual Δ K x : ℂ) := by
  let D := fderiv ℂ F (wickRotate x)
  have hD := congrArg D (wick_velocity x)
  simp only [map_sum, map_smul, smul_eq_mul] at hD
  have hs : (∑ i, (Δ : ℂ) * (wickRotate x i 0 * F (wickRotate x))) =
      Complex.I * Δ * (∑ i, (x i 0 : ℂ)) * K n x := by
    rw [show F (wickRotate x) = (K n x : ℂ) from he hx, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [wickRotate, ite_true]
    ring
  unfold residual component tubePartial
  rw [Finset.sum_add_distrib, hs, hD]
  unfold D timeWardResidual
  rw [wick_derivative hF hK he hx]
  push_cast
  ring

end UniqueCFT.Tube
end
