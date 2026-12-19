module

public import StressTensor.IsingIII.TTT.Ward.Flux
public import StressTensor.IsingIII.TTT.Ward.Radial
public import StressTensor.IsingIII.TTT.Ward.Coordinate

/-! The five-dimensional polarization trace of the reflected charge
and its radial integral determine the sum of the two coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

variable {K : Kernel} {C : ℝ}

private theorem trace_integral (F : Fin 3 → Fin 3 → Point 2 → ℝ)
    (hi : ∀ i j, Integrable (F i j) volume)
    (he : ∀ i j, (∫ u, F i j u) = 3 * C * contract (unitTest i j) (unitTest i j)) :
    (∫ u, ∑ i, ∑ j, F i j u) = 15 * C := by
  have hrow (i : Fin 3) : Integrable (fun u => ∑ j, F i j u) volume :=
    integrable_finsetSum _ fun j _ => hi i j
  have hrow' (i : Fin 3) : (∫ u, ∑ j, F i j u) =
      3 * C * (∑ j, contract (unitTest i j) (unitTest i j)) := by
    rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => he i j
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  simp only [hrow', ← Finset.mul_sum, trace_norm]
  ring

/-- The factor 15 is the stress dimension times the dimension of its
trace-free polarization space. The negative sign is the outward cutoff flux. -/
theorem integrated_trace (h : IsAdmissible K) (hq : HasTTCharge K C) :
    15 * C = -(4 * Real.pi) * (4 / 9 * (alpha K + 15 * gamma K) / (4 * Real.pi) ^ 3) := by
  obtain ⟨χ, f, S, hc, hb, hχ, hz, he, hf, hm⟩ := window_exists
  have hH : Continuous (Charge.shell χ) :=
    (continuous_const.mul hχ).smul (continuous_id.matrix_vecMulVec continuous_id)
  have hs (u : Point 2) (hu : u ∉ S) : Charge.shell χ u = 0 := by
    rw [Charge.shell, hz u hu, mul_zero, zero_smul]
  have ht := trace_integral (C := C)
    (fun i j u => far K 0 u (Charge.shell χ u) (unitTest i j))
    (fun i j => integrable_far_zero h hc (fun u hu => (hb u hu).1) hH hs (unitTest i j))
    (fun i j => integral_charge h hq hc hb hH hs he hf (unitTest i j)
      (Polar.symmetric _) (Polar.traceless _))
  simp only [far_trace h, integral_mul_const, hm] at ht
  exact ht.symm

/-- Ward normalization of the axial coefficients for any admissible kernel
carrying the diagonal TT charge. -/
theorem ward_identity (h : IsAdmissible K) (hq : HasTTCharge K C) :
    3 * C = -(2 / (45 * (4 * Real.pi) ^ 2)) * (2 * alpha K + 30 * gamma K) := by
  have he := integrated_trace h hq
  have hp := Real.pi_pos
  field_simp at he ⊢
  linarith only [he]

theorem sum_of_charge (h : IsAdmissible K) (hq : HasTTCharge K C)
    {d : ℝ × ℝ} (hd : WardSum.HasCoordinates K d) :
    d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 := by
  have he := integrated_trace h hq
  rw [coordinate_trace hd] at he
  have hp := Real.pi_pos
  field_simp at he
  linarith only [he]

end StressTensor.IsingIII.TTT.Ward
end
