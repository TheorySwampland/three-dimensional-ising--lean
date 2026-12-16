module

public import UniqueCFT.Entropy.Kosaki.Tensor
public import UniqueCFT.Lattice.Strip.Window.Single.Coupling
public import UniqueCFT.Lattice.Strip.Window.GermActual

/-! The magnetic product space as a real Hilbert tensor model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open MeasureTheory Entropy.Kosaki QFTModel.Ising3D Submodule
open scoped RealInnerProductSpace

def productModel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Submodule ℝ (Lp ℝ 2 μ)) :
    TensorModel P (productSpace P P) where
  pair a b := ⟨productVector a.val b.val, productVector_mem a.property b.property⟩
  inner_pair a b c d := productVector_inner a.val c.val b.val d.val
  total := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun f hf => ?_
    rw [Submodule.mem_bot]
    have h : f.val ∈ (productSpace P P)ᗮ := by
      rw [orthogonal_closure, mem_orthogonal']
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hw
        exact (Submodule.mem_orthogonal' _ _).mp hf _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span
            ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩))
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, zero_add]
      | smul c _ _ hx => rw [real_inner_smul_right, hx, mul_zero]
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal' _ _).mp h _ f.property))

/-- Tensor model of two independent magnetic samples. -/
def tensor (μ : FieldLaw) : TensorModel (Single.Plane μ) (Plane μ) :=
  productModel (UniqueCFT.Transfer.germSpace μ Set.univ)

theorem tensor_pair (μ : FieldLaw) (a b : Single.Plane μ) :
    ((tensor μ).pair a b).val = productVector a.val b.val := rfl

end UniqueCFT.StripWindow.Germ
end
