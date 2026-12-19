module

public import StressTensor.IsingIII.Score.Sparse.Definition
import StressTensor.Reflection.Translate

/-! The weighted tensor has the same translation and spin reversal
symmetries as the scalar weight. Its full support is contained in the
weight's box at each positive spacing. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {r : ℝ → ℕ} {W : Weight}

/-- Multiplication by an arbitrary scalar preserves the tensor symmetries. -/
theorem template_symmetric (ℓ : ℝ × ℝ) (W : Weight) (a : ℝ) (σ : SpinConfiguration)
    (x : Site) : (template ℓ W a σ x).IsSymm :=
  (tensor_symmetric ℓ σ x).smul _

theorem template_trace (ℓ : ℝ × ℝ) (W : Weight) (a : ℝ) (σ : SpinConfiguration)
    (x : Site) : (template ℓ W a σ x).trace = 0 := by
  rw [template, Matrix.trace_smul, tensor_trace, smul_zero]

theorem IsLocalWeight.template_continuous (h : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    (a : ℝ) (x : Site) : Continuous (fun σ => template ℓ W a σ x) :=
  continuous_matrix fun i j => (h.continuous a x).mul (continuous_entry ℓ x i j)

theorem IsLocalWeight.template_translate (h : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    (a : ℝ) (σ : SpinConfiguration) (x y : Site) :
    template ℓ W a (fun u => σ (u + y)) x = template ℓ W a σ (x + y) := by
  rw [template, template, h.translate, tensor_translate]

theorem IsLocalWeight.template_even (h : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    (a : ℝ) (σ : SpinConfiguration) (x : Site) :
    template ℓ W a (fun u => !(σ u)) x = template ℓ W a σ x := by
  rw [template, template, h.even, tensor_even]

/-- The radius-one stencil uses no spin outside the weight's box. -/
theorem IsLocalWeight.template_local (h : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    {a : ℝ} (ha : 0 < a) (x : Site) (σ τ : SpinConfiguration)
    (he : ∀ y ∈ box (r a), σ (y + x) = τ (y + x)) :
    template ℓ W a σ x = template ℓ W a τ x := by
  have hbox : box 1 ⊆ box (r a) := by
    intro y hy
    have hr := h.positive a ha
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    intro i
    have hi := hy i
    omega
  have ht (υ : SpinConfiguration) :
      latticeTensor ℓ (fun y => υ (y + x)) 0 = latticeTensor ℓ υ x := by
    rw [← tensor_translate, zero_add]
  have hT : latticeTensor ℓ σ x = latticeTensor ℓ τ x := by
    rw [← ht σ, ← ht τ]
    exact Matrix.ext fun i j => (Contact.template_cubic ℓ).support i j _ _
      (fun y hy => he y (hbox hy))
  rw [template, template, h.local_eq a x σ τ he, hT]

end StressTensor.IsingIII.Score.Sparse
end
