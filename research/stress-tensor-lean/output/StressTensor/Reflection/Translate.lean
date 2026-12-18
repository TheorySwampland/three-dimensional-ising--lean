module

public import StressTensor.Contact.Template
public import UniqueCFT.Lattice.Mirror.Translate
import UniqueCFT.Lattice.Mixing.Parity
import Mathlib.Tactic.Abel

/-! Translation of any finite word in lattice stress and magnetic fields.
Spin locality uses the same radius-one support as the contact argument.
The spin reversal identity also holds without any separation. -/

@[expose] public section
noncomputable section
namespace StressTensor

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open UniqueCFT.Mixing (SpinLocal shiftReading)

variable {k m : ℕ}

theorem tensor_translate (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x d : Site) :
    latticeTensor ℓ σ (x + d) = latticeTensor ℓ (fun y => σ (y + d)) x := by
  have hadd (p q : Site) : p + q + d = p + d + q := add_right_comm p q d
  have hsub (p q : Site) : p - q + d = p + d - q := by abel
  ext i j
  simp only [latticeTensor, Matrix.of_apply, bond, faceAverage, faceDifference, spinValue, hadd, hsub]

theorem tensor_local (ℓ : ℝ × ℝ) (x : Site) (i j : Fin 3) :
    SpinLocal (translate x (box 1)) (fun σ => latticeTensor ℓ σ x i j) := by
  have ht (σ : SpinConfiguration) :
      latticeTensor ℓ (fun y => σ (y + x)) 0 = latticeTensor ℓ σ x := by
    rw [← tensor_translate, zero_add]
  intro σ τ he
  change latticeTensor ℓ σ x i j = latticeTensor ℓ τ x i j
  rw [← ht σ, ← ht τ]
  exact ((Contact.template_cubic ℓ).support i j).shift x σ τ he

def latticeReading (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ)
    (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (σ : SpinConfiguration) : ℝ :=
  (∏ i, contract (A i) (latticeTensor ℓ σ (p i)) / a ^ 3) *
    ∏ j, (z a : ℝ) * spinValue σ (q j)

theorem lattice_reading_local (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ)
    (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    SpinLocal ((Finset.univ.biUnion fun i => translate (p i) (box 1)) ∪ Finset.univ.image q)
      (latticeReading z ℓ a p q A) := by
  intro σ τ h
  have ht (i : Fin k) : latticeTensor ℓ σ (p i) = latticeTensor ℓ τ (p i) := by
    ext d e
    apply tensor_local ℓ (p i) d e σ τ
    exact fun x hx => h x (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
  have hs (j : Fin m) : σ (q j) = τ (q j) :=
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ j)))
  simp only [latticeReading, ht, spinValue, hs]

/-- Stationarity with one common shift, for arbitrary lengths and with
all tensor stencils kept intact. -/
theorem lattice_moment_translate (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (d : Site) :
    latticeMoment ν z ℓ a (fun i => p i + d) (fun j => q j + d) A =
      latticeMoment ν z ℓ a p q A := by
  have h := (lattice_reading_local z ℓ a p q A).integral_translate ν d
  simpa only [latticeMoment, latticeReading, shiftReading, tensor_translate, spinValue] using h

/-- A mixed moment vanishes exactly for odd magnetic degree. -/
theorem lattice_moment_odd (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor)
    (hm : Odd m) : latticeMoment ν z ℓ a p q A = 0 := by
  have h := (lattice_reading_local z ℓ a p q A).integral_reversal ν
  have hf (σ : SpinConfiguration) :
      latticeReading z ℓ a p q A (fun x => !σ x) = -latticeReading z ℓ a p q A σ := by
    simp only [latticeReading, tensor_even, flip_spin, mul_neg, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin, hm.neg_one_pow, neg_one_mul]
  simp only [hf, integral_neg] at h
  exact neg_eq_self.mp h

end StressTensor
end
