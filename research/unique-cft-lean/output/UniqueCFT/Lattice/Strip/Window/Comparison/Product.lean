module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Observation
public import UniqueCFT.Entropy.Kosaki.Tensor.Strong

/-! Tensor products of strongly recovered one-sided words on the
original doubled spin chart. The matrix bounds are obtained from
the two given strong actions, including the transpose actions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open scoped RealInnerProductSpace Topology Matrix Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {P : ℕ → Pair} (b : ∀ n, Buffer (P n))
    (hV : Germ.Exhausts a (fun n => (b n).volume))
    {X : ∀ n, Matrix (Pattern (P n).first) (Pattern (P n).first) ℝ}
    {Y : ∀ n, Matrix (Pattern (P n).second) (Pattern (P n).second) ℝ}
    {x y : Single.Plane μ →L[ℝ] Single.Plane μ}

theorem product_strong
    (hx : Single.Approximates r (fun n => Finset.subset_union_left.trans (b n).contain) hV X x)
    (hy : Single.Approximates r (fun n => Finset.subset_union_right.trans (b n).contain) hV Y y) :
    StrongAction (StrongApproximation (Germ.actual r b hV).compare)
      (fun n => Fiber.act ((b n).Boundary × (b n).Extra) (X n ⊗ₖ Y n))
      ((Germ.tensor μ).act x y) := by
  obtain ⟨K,hK⟩ := hx.strong.bounded
  obtain ⟨L,hL⟩ := hy.strong.bounded
  have hk := (norm_nonneg _).trans (hK 0)
  have hu (n : ℕ) : ‖X n‖ ≤ K := (norm_le_exterior _).trans (hK n)
  have hv (n : ℕ) : ‖Y n‖ ≤ L := (norm_le_exterior _).trans (hL n)
  apply (Germ.tensor μ).strong_of_pair (Germ.actual r b hV).coupled.coupling (K := K*L)
  · intro n
    exact (Fiber.act_norm_le _ _).trans ((Interior.norm_tensor_le _ _).trans
      (mul_le_mul (hu n) (hv n) (norm_nonneg _) hk))
  intro f g
  have hf := StrongApproximation.self (first r b hV).compare f
  have hg := StrongApproximation.self (second r b hV).compare g
  refine ⟨_,strong_pair r b hV hf hg,?_⟩
  rw [TensorModel.act_pair]
  have ht := strong_pair r b hV (hx.strong.act _ _ hf) (hy.strong.act _ _ hg)
  unfold StrongApproximation at ht ⊢
  refine ht.congr fun n => ?_
  let z := (Germ.actual r b hV).compare n ((Germ.tensor μ).pair (x f) (y g))
  exact congrArg (fun w => ‖w - z‖) (act_pair (b n) (X n) (Y n)
    ((first r b hV).compare n f) ((second r b hV).compare n g)).symm

theorem product
    (hx : Single.Approximates r (fun n => Finset.subset_union_left.trans (b n).contain) hV X x)
    (hy : Single.Approximates r (fun n => Finset.subset_union_right.trans (b n).contain) hV Y y) :
    MatrixApproximation (fun n => fiberRepresentation ((b n).Boundary × (b n).Extra)
      (Pattern (P n).first × Pattern (P n).second)) (Germ.actual r b hV).compare
      (fun n => X n ⊗ₖ Y n) ((Germ.tensor μ).act x y) := by
  refine ⟨product_strong r b hV hx hy,?_⟩
  have hs := product_strong r b hV hx.transpose hy.transpose
  have he : ContinuousLinearMap.adjoint ((Germ.tensor μ).act x y) =
      (Germ.tensor μ).act (ContinuousLinearMap.adjoint x) (ContinuousLinearMap.adjoint y) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, TensorModel.act_star]
    rfl
  simp only [← MatrixRepresentation.transpose, ← Matrix.kroneckerMap_transpose, he]
  exact hs

end UniqueCFT.StripWindow.Comparison
end

