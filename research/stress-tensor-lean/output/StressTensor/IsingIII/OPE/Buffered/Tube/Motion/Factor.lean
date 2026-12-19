module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Polynomial
public import UniqueCFT.Conformal.Tube.Velocity

/-! Moving a polynomial coefficient through the distributional boundary.
The test multiplier is constructed from coordinates; it is independent
of both the tube function and its linear boundary. -/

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

/-- Multiplication before the boundary is multiplication by the real
restriction on joint tests after taking the boundary. -/
def Transfers (p : (Fin 3 → ℂ) → ℂ) : Prop :=
  ∀ {n : ℕ} (i : Fin n), ∃ T : Test 2 n →ₗ[ℂ] Test 2 n,
    (∀ (f : Test 2 n) (x : Config 2 n), T f x = p (fun a => (x i a : ℂ)) * f x) ∧
    ∀ {F : ComplexConfig 2 n → ℂ} {d : Test 2 n →ₗ[ℂ] ℂ}, Boundary F d →
      Boundary (fun z => p (z i) * F z) (d.comp T)

namespace Transfers

variable {p q : (Fin 3 → ℂ) → ℂ}

theorem coord (a : Fin 3) : Transfers (fun z => z a) := by
  intro n i
  refine ⟨(SchwartzMap.smulLeftCLM ℂ (fun x : Config 2 n => (x i a : ℂ))).toLinearMap, UniqueCFT.Tube.coord_apply i a, ?_⟩
  exact fun h => h.coordinate i a

theorem const (c : ℂ) : Transfers (fun _ => c) := by
  intro n i
  refine ⟨c • LinearMap.id, fun f x => rfl, ?_⟩
  intro F d h
  change Boundary _ (fun f => d (c • f))
  simpa only [map_smul, smul_eq_mul] using h.const_mul c

theorem add (hp : Transfers p) (hq : Transfers q) :
    Transfers (fun z => p z + q z) := by
  intro n i
  obtain ⟨T,ht,hT⟩ := hp i
  obtain ⟨U,hu,hU⟩ := hq i
  refine ⟨T + U, ?_, ?_⟩
  · intro f x
    change T f x + U f x = _
    rw [ht, hu, add_mul]
  · intro F d h
    change Boundary _ (fun f => d (T f + U f))
    simpa only [add_mul, map_add, LinearMap.comp_apply] using (hT h).add (hU h)

theorem neg (hp : Transfers p) : Transfers (fun z => -p z) := by
  intro n i
  obtain ⟨T,ht,hT⟩ := hp i
  refine ⟨-T, ?_, ?_⟩
  · intro f x
    change -(T f x) = _
    rw [ht, neg_mul]
  · intro F d h
    change Boundary _ (fun f => d (-T f))
    simpa only [neg_mul, map_neg, LinearMap.comp_apply, one_mul] using
      (hT h).const_mul (-1)

theorem sub (hp : Transfers p) (hq : Transfers q) :
    Transfers (fun z => p z - q z) := by
  simp only [sub_eq_add_neg]
  exact Transfers.add (p := p) (q := fun z => -q z) hp hq.neg

theorem mul (hp : Transfers p) (hq : Transfers q) :
    Transfers (fun z => p z * q z) := by
  intro n i
  obtain ⟨T,ht,hT⟩ := hp i
  obtain ⟨U,hu,hU⟩ := hq i
  refine ⟨U.comp T, ?_, ?_⟩
  · intro f x
    rw [LinearMap.comp_apply, hu, ht, mul_assoc, mul_left_comm]
  · intro F d h
    simp only [mul_assoc]
    exact hT (hU h)

theorem sq (hp : Transfers p) : Transfers (fun z => p z ^ 2) := by
  simp only [pow_two]
  exact hp.mul hp

end Transfers

#check @Transfers
#print axioms Transfers
#check @Transfers.coord
#print axioms Transfers.coord
#check @Transfers.const
#print axioms Transfers.const
#check @Transfers.add
#print axioms Transfers.add
#check @Transfers.neg
#print axioms Transfers.neg
#check @Transfers.sub
#print axioms Transfers.sub
#check @Transfers.mul
#print axioms Transfers.mul
#check @Transfers.sq
#print axioms Transfers.sq

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
