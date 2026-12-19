module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Insert
public import StressTensor.IsingIII.WardCharge.Observable.Local.Cut.Closed
import Mathlib.Tactic.Ring

/-! Boundary values for coordinate multiplication. The imaginary
displacement contributes a vanishing scalar times the original smeared
tube. Additivity in the real slot follows from uniqueness of the limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

namespace Factor

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ψ : ComplexConfig 2 n → E} {ψ : (Fin n → RealTest) → E} (h : WeakEdge Ψ ψ) (i : Fin n)

include h

theorem const_edge (c : ℝ) : WeakEdge (fun z => (c : ℂ) • Ψ z)
    (fun f => ψ ((const c).insert i f)) := by
  refine ⟨(h.smul c).holo, fun L f hf η hη => ?_⟩
  refine (h.limit L _ ((const c).insert_compact i hf) η hη).congr fun ε => ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [insert_tensor, real, map_smul, smul_eq_mul]
  ring

theorem coord_edge (j : Fin 3) : WeakEdge (fun z => z i j • Ψ z)
    (fun f => ψ ((coord j).insert i f)) := by
  constructor
  · intro L
    have hd : Differentiable ℂ (fun z : ComplexConfig 2 n => z i j) := by fun_prop
    simp only [map_smul, smul_eq_mul]
    exact hd.differentiableOn.mul (h.holo L)
  · intro L f hf η hη
    have hc := (coord j).insert_compact i hf
    have hs : Tendsto (fun ε : ℝ => (ε : ℂ) * (η i j : ℂ) * Complex.I)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => (ε : ℂ) * (η i j : ℂ) * Complex.I)
        by fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    have ht := (h.limit L _ hc η hη).add (hs.mul (h.limit L f hf η hη))
    rw [zero_mul, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← integral_const_mul, ← integral_add (h.integrable L hc hη hε)
      ((h.integrable L hf hη hε).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    rw [insert_tensor, real, map_smul, smul_eq_mul]
    unfold approach
    ring

theorem insert_add_reading (p q : Factor) (L : E →L[ℂ] ℂ) {f : Fin n → RealTest}
    (hf : ∀ j, HasCompactSupport ⇑(f j)) {η : Config 2 n} (hη : ForwardDirection η) :
    L (ψ ((p.add q).insert i f)) = L (ψ (p.insert i f)) + L (ψ (q.insert i f)) := by
  have hp := p.insert_compact i hf
  have hq := q.insert_compact i hf
  refine tendsto_nhds_unique (h.limit L _ ((p.add q).insert_compact i hf) η hη)
    (((h.limit L _ hp η hη).add (h.limit L _ hq η hη)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_add (h.integrable L hp hη hε) (h.integrable L hq hη hε)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [insert_tensor, real, Pi.add_apply, Complex.ofReal_add, add_mul, mul_add]

end Factor
end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end
