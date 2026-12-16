module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Pull the two-point form back along the lift in the first slot
and along the center inclusion in the second. The two slots have the
same residue. Symmetry of the derivative product is needed only after
passing to each finite arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open scoped RealInnerProductSpace

section Ring

variable {A R E X V : Type*} [CommRing A] [CommRing R]
    [AddCommGroup E] [Module A E] [AddCommGroup X] [Module A X]
    [AddCommGroup V] [Module A V]
    (L : X →ₗ[A] V) (J i : E →ₗ[A] X) (H : V →ₗ[A] V →ₗ[A] A)

def transport : E →ₗ[A] E →ₗ[A] A := H.compl₁₂ (L.comp J) (L.comp i)

theorem transport_apply (v w : E) :
    transport L J i H v w = H (L (J v)) (L (i w)) := rfl

variable {D : Module.End A E} {T : Module.End A X} {U : Module.End A V}

theorem transport_product (hD : ∀ y, T (J y) - J y = i (D y))
    (hL : ∀ y, L (T y) = U (L y)) (v w : E) :
    transport L J i H v (D w) =
      H (L (J v)) (U (L (J w))) - H (L (J v)) (L (J w)) := by
  rw [transport_apply,←hD,map_sub,hL,map_sub]

theorem transport_symmetric (hD : ∀ y, T (J y) - J y = i (D y))
    (hL : ∀ y, L (T y) = U (L y)) (ψ : A →+* R)
    (hH : ∀ v w, ψ (H v w) = ψ (H w v) ∧ ψ (H (U v) w) = ψ (H v (U w)))
    (v w : E) : ψ (transport L J i H v (D w)) = ψ (transport L J i H w (D v)) := by
  rw [transport_product L J i H hD hL,transport_product L J i H hD hL,
    map_sub,map_sub,← (hH (L (J v)) (L (J w))).2,(hH (U (L (J v))) (L (J w))).1,
    (hH (L (J v)) (L (J w))).1]

end Ring

section Center

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (l : E →L[ℝ] V)

def centerForm : E →L[ℝ] E →L[ℝ] ℝ :=
  let H : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  (((ContinuousLinearMap.compL ℝ E V ℝ).flip l).comp H).comp l

theorem centerForm_apply (v w : E) : centerForm l v w = ⟪l v,l w⟫ := rfl

theorem centerForm_positive (h : Function.Injective l) (v : E) (hv : v ≠ 0) :
    0 < centerForm l v v := by
  rw [centerForm_apply,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun he => hv (h (he.trans (map_zero l).symm))))

end Center

end UniqueCFT.Rigidity.Arc
end
