module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Factor
import Mathlib.Tactic.FinCases

/-! The polynomial Ward operator has a compact-test boundary. Taking
the derivative after multiplication in the transpose incorporates the
divergence of each velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

open UniqueCFT.Tube

theorem speed_real (k : Fin 10) (x : Point 2) (a : Fin 3) :
    speed k (fun b => (x b : ℂ)) a = (Ward.velocity k x a : ℂ) := by
  fin_cases k <;> fin_cases a <;>
    simp [speed, specialC, pairingC, Ward.velocity, Ward.special, Ward.pairing]

theorem scale_real (k : Fin 10) (x : Point 2) :
    scale k (fun b => (x b : ℂ)) = (Ward.weight k x : ℂ) := by
  fin_cases k <;> simp [scale, Ward.weight]

theorem speed_transfers (k : Fin 10) (a : Fin 3) :
    Transfers (fun z => speed k z a) := by
  fin_cases k <;> fin_cases a <;> simp [speed, specialC, pairingC]
  all_goals
    repeat' first
    | exact Transfers.coord _
    | exact Transfers.const _
    | apply Transfers.neg
    | apply Transfers.sub
    | apply Transfers.mul

theorem scale_transfers (k : Fin 10) : Transfers (scale k) := by
  unfold scale
  fin_cases k <;> simp
  all_goals
    repeat' first
    | exact Transfers.coord _
    | exact Transfers.const _
    | apply Transfers.neg
    | apply Transfers.mul

private def derivative (d : Test 2 n →ₗ[ℂ] ℂ) (i : Fin n) (a : Fin 3) :
    Test 2 n →ₗ[ℂ] ℂ :=
  -(d.comp ((SchwartzMap.evalCLM ℂ _ _ (basis i a)).comp
    (SchwartzMap.fderivCLM ℂ _ _)).toLinearMap)

/-- The two multipliers on tests and their action on an arbitrary
linear representative of the compact boundary. -/
theorem action_boundary {F : ComplexConfig 2 n → ℂ} {d : Test 2 n →ₗ[ℂ] ℂ}
    (hF : Boundary F d) (Δ : ℝ) (i : Fin n) (k : Fin 10) :
    ∃ (V : Fin 3 → Test 2 n →ₗ[ℂ] Test 2 n) (B : Test 2 n →ₗ[ℂ] Test 2 n),
      (∀ a f x, V a f x = (Ward.velocity k (x i) a : ℂ) * f x) ∧
      (∀ f x, B f x = (Ward.weight k (x i) : ℂ) * f x) ∧
      Boundary (action F Δ i k)
        (fun f => d ((Δ : ℂ) • B f - ∑ a, testDeriv i a (V a f))) := by
  choose V hV hv using fun a : Fin 3 => speed_transfers k a i
  obtain ⟨B,hB,hb⟩ := scale_transfers k i
  refine ⟨V,B,fun a f x => ?_,fun f x => ?_,?_⟩
  · exact (hV a f x).trans (congrArg (· * f x) (speed_real k (x i) a))
  · rw [hB, scale_real]
  have hd (a) : Boundary (tubePartial i a F) (derivative d i a) :=
    hF.differentiate i a
  have hx (a) : Boundary (fun z => speed k (z i) a * tubePartial i a F z)
      (fun f => -d (testDeriv i a (V a f))) := hv a (hd a)
  have hy : Boundary (fun z => (Δ : ℂ) * (scale k (z i) * F z))
      (fun f => (Δ : ℂ) * d (B f)) := (hb hF).const_mul Δ
  have h := (boundary_sum hx).add hy
  change Boundary (fun z => (∑ a, speed k (z i) a * tubePartial i a F z) +
    (Δ : ℂ) * scale k (z i) * F z) _
  simpa only [mul_assoc, map_add, map_neg, map_smul, map_sum, smul_eq_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg, add_comm] using h

#check @speed_real
#print axioms speed_real
#check @scale_real
#print axioms scale_real
#check @speed_transfers
#print axioms speed_transfers
#check @scale_transfers
#print axioms scale_transfers
#check @action_boundary
#print axioms action_boundary

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
