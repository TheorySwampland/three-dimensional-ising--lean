module

public import UniqueCFT.Entropy.Kosaki.Tensor

/-! Full projections may be removed from the two sides of an operator
identity, by testing on the dense spans of their translates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (M : TensorModel E F) {A B : StarSubalgebra ℝ (E →L[ℝ] E)}
    {T : F →L[ℝ] F}

omit [CompleteSpace F] in
theorem FullCorner.equalizer (P : FullCorner A) {f g : E →ₗ[ℝ] F}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a ∈ A, ∀ x, f (a (P.proj x)) = g (a (P.proj x))) (x : E) :
    f x = g x := by
  have hx : x ∈ (Submodule.span ℝ {u | ∃ a ∈ A, ∃ y, u = a (P.proj y)}).topologicalClosure :=
    by rw [P.total]; trivial
  refine closure_minimal ?_ (isClosed_eq hf hg) hx
  intro u hu
  change f u = g u
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,ha,y,rfl⟩ := hu
    exact h a ha y
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul r _ _ ha => rw [map_smul,map_smul,ha]

namespace TensorModel

variable (P : FullCorner A) (Q : FullCorner B) {V : F →L[ℝ] F}

theorem right_full
    (h : ∀ a ∈ A, ∀ b ∈ B,
      T * M.act (a * P.proj) (b * Q.proj) = V * M.act (a * P.proj) (b * Q.proj)) :
    T = V := by
  apply M.ext_act
  intro x y
  apply P.equalizer (f := T.toLinearMap.comp (M.bilinear.flip y))
    (g := V.toLinearMap.comp (M.bilinear.flip y))
    (T.continuous.comp (M.continuous_left y)) (V.continuous.comp (M.continuous_left y)) _ x
  intro a ha u
  let z := a (P.proj u)
  apply Q.equalizer (f := T.toLinearMap.comp (M.bilinear z))
    (g := V.toLinearMap.comp (M.bilinear z))
    (T.continuous.comp (M.continuous_right z)) (V.continuous.comp (M.continuous_right z)) _ y
  intro b hb v
  have he := DFunLike.congr_fun (h a ha b hb) (M.pair u v)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, act_pair] at he
  exact he

theorem left_full
    (h : ∀ a ∈ A, ∀ b ∈ B,
      M.act (P.proj * a) (Q.proj * b) * T = M.act (P.proj * a) (Q.proj * b) * V) :
    T = V := by
  apply star_injective
  apply M.right_full P Q
  intro a ha b hb
  have he := congrArg star (h (star a) (star_mem ha) (star b) (star_mem hb))
  rwa [star_mul, star_mul, act_star, star_mul, star_mul, star_star, star_star,
    P.projection.isSelfAdjoint.star_eq, Q.projection.isSelfAdjoint.star_eq] at he

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

