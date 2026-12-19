module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Boundary
public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Wick

/-! Real polynomial multipliers preserve weak tube boundary values.
The ten translated generators use only these multipliers in each slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ψ : ComplexConfig 2 n → E} {ψ : (Fin n → RealTest) → E}

/-- Transport a polynomial from the holomorphic coordinate into one real test.
No linearity of the boundary assignment is needed as an input. -/
theorem Factor.edge (h : WeakEdge Ψ ψ) (i : Fin n) (p : Factor) :
    WeakEdge (fun z => p.eval (z i) • Ψ z) (fun f => ψ (p.insert i f)) := by
  induction p generalizing Ψ ψ with
  | const c => exact const_edge h i c
  | coord j => exact coord_edge h i j
  | add p q hp hq =>
    have hs := (hp h).add (hq h)
    simp only [eval, Pi.add_apply, add_smul]
    refine ⟨hs.holo, fun L f hf η hη => ?_⟩
    rw [insert_add_reading h i p q L hf hη, ← map_add]
    exact hs.limit L f hf η hη
  | mul p q hp hq =>
    simp only [eval, Pi.mul_apply, mul_smul, insert_mul]
    exact hp (hq h)

/-- Exact real window of the translated Ward coefficient at this slot. -/
theorem weighted_edge (h : WeakEdge Ψ ψ) (i : Fin n) (k l : Fin 10) :
    WeakEdge (fun z => coeff k l (z i) • Ψ z)
      (fun f => ψ (Function.update f i (weighted k l (f i)))) :=
  Factor.edge h i (entry k l)

end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end
