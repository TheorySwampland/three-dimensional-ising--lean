module

public import StressTensor.Mirror.Noise.Move
public import StressTensor.Contact.Principal
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.Mixing.Parity
import Mathlib.Data.Matrix.Basis

/-! A constant close detector probes only the trace part of the
magnetic charge. The spin mean vanishes for every polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Affine (rotate domain)
open Matrix

private theorem off_entry {i j : Fin 3} (h : i ≠ j) (b : ℝ) :
    rotate (Cube.axisReflection i) (single i j b) = -single i j b := by
  ext k l
  by_cases he : i = k ∧ j = l
  · rcases he with ⟨rfl,rfl⟩
    simp [rotate, Cube.axisReflection, Cube.sign, h.symm]
  simp [rotate, Cube.axisReflection, Cube.sign, single_apply, he]

private theorem diag_entry (i : Fin 3) (b : ℝ) :
    rotate (Cube.exchange 0 i) (single 0 0 b) = single i i b := by
  have he (j : Fin 3) : 0 = Equiv.swap 0 i j ↔ i = j := by
    rw [← Equiv.symm_apply_eq, Equiv.symm_swap, Equiv.swap_apply_left]
  ext k l
  simp only [rotate, Cube.exchange, Cube.sign, of_apply, Bool.false_eq_true, ite_false,
    single_apply, he]

theorem trace_of_cube (L : Tensor →ₗ[ℝ] ℝ)
    (h : ∀ (g : Cube) (A : Tensor), L (rotate g A) = L A) (A : Tensor) :
    L A = A.trace * L (single 0 0 1) := by
  have hd (i : Fin 3) : L (single i i (A i i)) = A i i * L (single 0 0 1) := by
    rw [← diag_entry, h, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have ho {i j : Fin 3} (hn : i ≠ j) : L (single i j (A i j)) = 0 := by
    have hu := h (Cube.axisReflection i) (single i j (A i j))
    rw [off_entry hn, map_neg] at hu
    exact eq_zero_of_neg_eq hu
  conv => lhs; rw [matrix_eq_sum_single A]
  simp only [trace, diag_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · exact hd i
  · exact fun j _ hj => ho hj.symm
  simp

variable (ν : CriticalState) {s : ℕ}

theorem constantLeg_mean (s : ℕ) (M : ℝ) (A : Tensor) (c : ℝ) :
    (∫ σ, constantLeg ν s M A c σ ∂ν.val.toMeasure) = 0 := by
  have h := (noiseLeg_local ν (domain s M) s 0 A (fun _ => c)).integral_reversal ν
  simp only [noiseLeg_flip, integral_neg] at h
  exact eq_zero_of_neg_eq h

theorem constantLeg_trace (hs : Odd s) (M : ℝ) (A : Tensor)
    (c : ℝ) (o : Contact.Origin ν) :
    o.L (constantLeg ν s M A c) =
      A.trace * o.L (constantLeg ν s M (single 0 0 1) c) := by
  apply trace_of_cube (o.L.comp (noiseMap ν (domain s M) s 0 (fun _ => c))) _ A
  intro g T
  change o.L (constantLeg ν s M (rotate g T) c) = o.L (constantLeg ν s M T c)
  rw [show constantLeg ν s M (rotate g T) c =
    (fun σ => constantLeg ν s M T c (σ ∘ g.site)) from
      (funext (constantLeg_cube ν hs M T c g)).symm]
  exact Contact.charge_cube o.magnetic (signedDeterminant ν) g
    (noiseLeg_local ν (domain s M) s 0 T (fun _ => c))

theorem constantLeg_cancel (hs : Odd s) (M : ℝ) (A : Tensor)
    (c : ℝ) (o : Contact.Origin ν) (ht : A.trace = 0) :
    (∫ σ, constantLeg ν s M A c σ ∂ν.val.toMeasure) = 0 ∧
      o.L (constantLeg ν s M A c) = 0 := by
  refine ⟨constantLeg_mean ν s M A c, ?_⟩
  rw [constantLeg_trace ν hs M A c o, ht, zero_mul]

end StressTensor.Ward
end
