module

public import StressTensor.Unit.Covariance
public import StressTensor.Unit.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruction of every symmetric traceless polarization from the
two calibrated lattice channels. Coordinate permutations, including their
action on the exterior records, are performed before taking any limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing StressTensor.Mirror StressTensor.Contact
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Measurement (shear symmetricProbe)

def permute (a : Cube) (A : Tensor) : Tensor :=
  Matrix.of fun i j => A (a.axis i) (a.axis j)

def diagonalTest (i j : Fin 3) : Tensor := Matrix.single i i 1 - Matrix.single j j 1

def faceTest (i j : Fin 3) : Tensor :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)

theorem permute_diagonal (a : Cube) :
    permute a shear = diagonalTest (a.axis.symm 0) (a.axis.symm 1) := by
  ext i j
  simp only [permute, shear, diagonalTest, Matrix.of_apply, Matrix.sub_apply, Matrix.single_apply,
    Equiv.symm_apply_eq]

theorem permute_face (a : Cube) :
    permute a (symmetricProbe 1) = faceTest (a.axis.symm 0) (a.axis.symm 1) := by
  ext i j
  simp only [permute, symmetricProbe, faceTest, Matrix.of_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.single_apply, Equiv.symm_apply_eq]

theorem polarization_decomposition (A : Tensor) (hs : A.IsSymm) (ht : A.trace = 0) :
    A = A 0 0 • diagonalTest 0 2 + A 1 1 • diagonalTest 1 2 +
      (2 * A 0 1) • faceTest 0 1 + (2 * A 0 2) • faceTest 0 2 +
      (2 * A 1 2) • faceTest 1 2 := by
  have he (i j : Fin 3) : A j i = A i j := congrArg (fun B : Tensor => B i j) hs.eq
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalTest, faceTest, Matrix.single_apply] <;>
    linarith only [ht, he 0 1, he 0 2, he 1 2]

theorem template_permute (ℓ : ℝ × ℝ) (a : Cube) (ha : ∀ i, a.reverse i = false)
    (σ : SpinConfiguration) (i j : Fin 3) :
    latticeTensor ℓ (σ ∘ a.site) 0 i j =
      latticeTensor ℓ σ 0 (a.axis.symm i) (a.axis.symm j) := by
  by_cases hij : i = j
  · subst j
    simp only [latticeTensor, Matrix.of_apply, ite_true, site_bond]
    rw [a.axis.symm.sum_comp (bond σ 0)]
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij,
    ite_eq_right (a.axis.symm.injective.ne hij), face_perm a ha]

theorem contract_permute (ℓ : ℝ × ℝ) (a : Cube) (ha : ∀ i, a.reverse i = false)
    (σ : SpinConfiguration) (A : Tensor) :
    contract (latticeTensor ℓ (σ ∘ a.site) 0) A =
      contract (latticeTensor ℓ σ 0) (permute a A) := by
  let v (i j : Fin 3) := latticeTensor ℓ (σ ∘ a.site) 0 i j * A i j
  change (∑ i, ∑ j, v i j) = _
  rw [← Equiv.sum_comp a.axis (fun i => ∑ j, v i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp a.axis (v (a.axis i))]
  simp only [v, template_permute ℓ a ha, Equiv.symm_apply_apply, permute, Matrix.of_apply]

namespace Cell

/-- Difference between the integrated cell and the fixed one-ring reading. -/
def error (P : Tensor → Cell) (ℓ : ℝ × ℝ) (A : Tensor)
    (S : ℝ) (σ : SpinConfiguration) : ℝ :=
  (P A).value S σ - contract (latticeTensor ℓ σ 0) A

variable {ν : CriticalState} {P : Tensor → Cell} {ℓ : ℝ × ℝ}
    {A B : Tensor} {τ : ℝ}

theorem Covariant.add_bound (h : Covariant P) (ha : Bound ν (error P ℓ A) τ)
    (hb : Bound ν (error P ℓ B) τ) : Bound ν (error P ℓ (A+B)) τ := by
  have he : error P ℓ (A+B) = fun S σ => error P ℓ A S σ + error P ℓ B S σ := by
    funext S σ
    simp only [error, h.add, Pi.add_apply, contract, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  rw [he]
  exact ha.add hb

theorem Covariant.smul_bound (h : Covariant P) (ha : Bound ν (error P ℓ A) τ) (c : ℝ) :
    Bound ν (error P ℓ (c • A)) τ := by
  have he : error P ℓ (c • A) = fun S σ => c * error P ℓ A S σ := by
    funext S σ
    simp only [error, h.smul, Pi.smul_apply, smul_eq_mul, contract_comm (latticeTensor _ _ _),
      contract_smul_left, mul_sub]
  rw [he]
  exact ha.smul c

theorem Covariant.permute_bound (h : Covariant P) (ha : Bound ν (error P ℓ A) τ)
    (a : Cube) (hp : ∀ i, a.reverse i = false) : Bound ν (error P ℓ (permute a A)) τ := by
  have he : error P ℓ (permute a A) = fun S σ => error P ℓ A S (σ ∘ a.site) := by
    funext S σ
    rw [error, error, h.perm a hp, contract_permute ℓ a hp]
    rfl
  rw [he]
  exact ha.relabel a

theorem Covariant.reconstruct (h : Covariant P)
    (hd : Bound ν (error P ℓ shear) τ)
    (hf : Bound ν (error P ℓ (symmetricProbe 1)) τ)
    (hs : A.IsSymm) (ht : A.trace = 0) : Bound ν (error P ℓ A) τ := by
  have he (i j : Fin 3) (hij : i ≠ j) :
      Bound ν (error P ℓ (diagonalTest i j)) τ ∧ Bound ν (error P ℓ (faceTest i j)) τ := by
    obtain ⟨a, ha, hi, hj⟩ := axes hij
    have hx := h.permute_bound hd a ha
    have hy := h.permute_bound hf a ha
    rw [permute_diagonal, hi, hj] at hx
    rw [permute_face, hi, hj] at hy
    exact ⟨hx, hy⟩
  obtain ⟨ha, hb⟩ := he 0 2 (by decide)
  obtain ⟨hc, hd'⟩ := he 1 2 (by decide)
  have hf' := (he 0 1 (by decide)).2
  rw [polarization_decomposition A hs ht]
  exact h.add_bound (h.add_bound (h.add_bound
    (h.add_bound (h.smul_bound ha _) (h.smul_bound hc _))
      (h.smul_bound hf' _)) (h.smul_bound hb _)) (h.smul_bound hd' _)

theorem bound_channel (j : Channel)
    (h : ExteriorEstimate ((P j.polarization).exterior ν) (forecast ν j.support)
      (fun _ => -1 / j.amount ℓ) τ) :
    Bound ν (error P ℓ j.polarization) τ := by
  have he : error P ℓ j.polarization = fun S σ =>
      (P j.polarization).value S σ - (-1 / j.amount ℓ) * j.raw σ := by
    funext S σ
    rw [error, contract_comm, j.contraction]
    simp only [shiftReading, add_zero]
    ring
  rw [he]
  exact (bound_iff (P j.polarization).support j.support _).mpr h

/-- The actual L² forecast error for any symmetric traceless input. -/
theorem Covariant.matrix_estimate {d f : ℝ} (h : Covariant P)
    (hd : ExteriorEstimate ((P shear).exterior ν) (forecast ν Channel.bond.support)
      (fun _ => -1 / ℓ.1) d)
    (hf : ExteriorEstimate ((P (symmetricProbe 1)).exterior ν) (forecast ν Channel.face.support)
      (fun _ => -1 / ℓ.2) f)
    (hs : A.IsSymm) (ht : A.trace = 0) :
    ExteriorEstimate ((P A).exterior ν) (forecast ν ((template_cubic ℓ).local_contract A))
      (fun _ => 1) (min d f) := by
  have hb := (bound_channel (P := P) (ν := ν) (ℓ := ℓ) .bond hd).weaken (min_le_left d f)
  have hF := (bound_channel (P := P) (ν := ν) (ℓ := ℓ) .face hf).weaken (min_le_right d f)
  apply (bound_iff (P A).support ((template_cubic ℓ).local_contract A) (fun _ => 1)).mp
  simp only [one_mul]
  exact h.reconstruct hb hF hs ht

end Cell
end StressTensor.Unit
end
