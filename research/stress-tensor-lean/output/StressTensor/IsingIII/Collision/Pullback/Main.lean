module

public import StressTensor.IsingIII.Collision.Pullback.Jet
import NonzeroQFT.AngularDensityUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Pull the magnetic differential identity back to the difference
of the reflected and unreflected collision configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Pullback

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)

variable {μ : FieldLaw} {K : CorrelationKernel} {m : ℕ} {t : ℝ} {x : Space}

private theorem kernel_smooth (hK : RepresentsSeparatedMoments μ K)
    {y : Space} (hi : Function.Injective y) : ContDiffAt ℝ ∞ (K 4) y := by
  obtain ⟨_, _, hs⟩ := hK
  exact (hs 4).1.contDiffAt ((isOpen_setOf_injective_config 2 4).mem_nhds hi)

private theorem placed_smooth (hK : RepresentsSeparatedMoments μ K)
    {b : Bool} (hi : Function.Injective (place b t x)) :
    ContDiffAt ℝ ∞ (fun y => K 4 (place b t y)) x :=
  (kernel_smooth hK hi).comp x (placement b t).contDiff.contDiffAt

/-- Smoothness at a point only uses separation of the two configurations
being compared there. -/
theorem smooth (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ)
    (hi : ∀ b, Function.Injective (place b t x)) :
    ContDiffAt ℝ ∞ (contrast K Δ t) x :=
  contDiffAt_const.mul ((placed_smooth hK (hi false)).sub (placed_smooth hK (hi true)))

/-- A vanishing magnetic charge annihilates the normalized contrast at
every point where both placements are separated. -/
theorem zero (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ)
    (hi : ∀ b, Function.Injective (place b t x)) (hv : Vanishes m K) :
    charge m t (contrast K Δ t) x = 0 := by
  let c := (2 * t) ^ (2 * Δ) / (2 * t) ^ 3
  have he : contrast K Δ t = fun y =>
      c * K 4 (place false t y) - c * K 4 (place true t y) :=
    funext fun _ => mul_sub _ _ _
  have hd (b : Bool) : ContDiffAt ℝ m (fun y => c * K 4 (place b t y)) x :=
    contDiffAt_const.mul ((placed_smooth hK (hi b)).of_le (by simp))
  have hk (b : Bool) : ContDiffAt ℝ m (K 4) (place b t x) :=
    (kernel_smooth hK (hi b)).of_le (by simp)
  rw [he, charge_sub (hd false) (hd true),
    charge_place (hk false) (hi false) hv, charge_place (hk true) (hi true) hv, sub_self]

end StressTensor.IsingIII.Collision.Pullback
end
