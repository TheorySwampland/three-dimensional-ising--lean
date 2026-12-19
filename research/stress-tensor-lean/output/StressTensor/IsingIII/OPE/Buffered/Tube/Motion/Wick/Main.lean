module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Wick.Frame
import StressTensor.IsingIII.RealTime.Continuation.Identity
import Mathlib.Tactic.Ring

/-! The infinitesimal action at one scalar slot on the positive Wick
section determines its holomorphic continuation on the absolute tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {n : ℕ}

#check @StressTensor.IsingIII.RealTime.Continuation.eq_of_wick
#check @UniqueCFT.Tube.partial_holo
#check @IsingI.wickRotate_mem_forwardTube

variable {F G : ComplexConfig 2 n → ℂ}

theorem differentiable_speed (k : Fin 10) (a : Fin 3) :
    Differentiable ℂ (fun z => speed k z a) := by
  fin_cases k <;> fin_cases a <;>
    simp [speed, specialC, pairingC] <;> fun_prop

theorem differentiable_scale (k : Fin 10) : Differentiable ℂ (scale k) := by
  unfold scale
  fin_cases k <;> simp <;> fun_prop

theorem action_holo (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (Δ : ℝ) (i : Fin n) (k : Fin 10) :
    DifferentiableOn ℂ (action F Δ i k) (forwardTube 2 n) := by
  have hi : Differentiable ℂ (fun z : ComplexConfig 2 n => z i) := differentiable_apply i
  unfold action
  refine DifferentiableOn.add (DifferentiableOn.fun_sum fun a _ => ?_)
    ((((differentiable_scale k).comp hi).differentiableOn.const_mul (Δ : ℂ)).mul hF)
  exact ((differentiable_speed k a).comp hi).differentiableOn.mul (UniqueCFT.Tube.partial_holo hF i a)

theorem wick_action (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (Δ : ℝ) (i : Fin n) (k : Fin 10) {x : Config 2 n} (hx : wickRotate x ∈ forwardTube 2 n) :
    action F Δ i k (wickRotate x) = phase k * euclidean F Δ i (generator k) x := by
  rw [action, euclidean, wick_scale, wick_speed, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · rw [wick_coordinate_derivative hF hx]
    ring
  · ring

/-- Strictly increasing positive Euclidean times suffice to identify the
action throughout the tube for each of the ten independent generators. -/
theorem action_eq
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (Δ : ℝ) (i : Fin n) (k : Fin 10)
    (h : ∀ x : Config 2 n, (∀ j, 0 < x j 0) → StrictMono (fun j => x j 0) →
      G (wickRotate x) = phase k * euclidean F Δ i (generator k) x)
    {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    G z = action F Δ i k z := by
  refine StressTensor.IsingIII.RealTime.Continuation.eq_of_wick hG
    (action_holo hF Δ i k) ?_ z hz
  intro x hx
  rw [wick_action hF Δ i k (IsingI.wickRotate_mem_forwardTube hx)]
  exact h x (fun j => (hx j).1) (fun j l hjl => (hx j).2 l hjl)

#check @differentiable_speed
#print axioms differentiable_speed
#check @differentiable_scale
#print axioms differentiable_scale
#check @action_holo
#print axioms action_holo
#check @wick_action
#print axioms wick_action
#check @action_eq
#print axioms action_eq

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
