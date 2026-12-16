module

public import UniqueCFT.Entropy.Kosaki.Tensor

/-! One-sided commutant tests extend from a symmetric generating
family to its full bicommutant by taking scalar matrix coefficients
in the spectator factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

namespace TensorModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (M : TensorModel E F) {A B : StarSubalgebra ℝ (E →L[ℝ] E)}
    {T : F →L[ℝ] F}

def reverse : TensorModel E F where
  pair x y := M.pair y x
  inner_pair a b c d := by rw [inner_pair, mul_comm]
  total := by
    apply top_unique
    rw [← M.total]
    exact Submodule.topologicalClosure_mono (Submodule.span_mono
      (by rintro _ ⟨x,y,rfl⟩; exact ⟨y,x,rfl⟩))

omit [CompleteSpace E] in
theorem reverse_act (a b : E →L[ℝ] E) : M.reverse.act a b = M.act b a := by
  apply M.reverse.ext_act
  intro x y
  rw [act_pair, show M.reverse.pair x y = M.pair y x from rfl, act_pair]
  rfl

def leg (y : E) : E →L[ℝ] F :=
  (M.bilinear.flip y).mkContinuous ‖y‖ fun x => ((M.norm_pair x y).trans (mul_comm _ _)).le

def slice (T : F →L[ℝ] F) (y z : E) : E →L[ℝ] E :=
  (M.leg z).adjoint.comp (T.comp (M.leg y))

theorem slice_inner (T : F →L[ℝ] F) (y z x w : E) :
    ⟪M.slice T y z x,w⟫ = ⟪T (M.pair x y),M.pair w z⟫ := by
  rw [slice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem slice_commute {a : E →L[ℝ] E} :
    M.act a 1 * T = T * M.act a 1 ↔ ∀ y z, a * M.slice T y z = M.slice T y z * a := by
  have he (x y w z : E) :
      ⟪(M.act a 1 * T) (M.pair x y),M.pair w z⟫ =
        ⟪(T * M.act a 1) (M.pair x y),M.pair w z⟫ ↔
      ⟪(a * M.slice T y z) x,w⟫ = ⟪(M.slice T y z * a) x,w⟫ := by
    simp only [mul_apply_eq_comp]
    rw [← ContinuousLinearMap.adjoint_inner_right (M.act a 1),
      ← ContinuousLinearMap.star_eq_adjoint, act_star, star_one, act_pair, act_pair,
      ← ContinuousLinearMap.adjoint_inner_right a, ← ContinuousLinearMap.star_eq_adjoint,
      slice_inner, slice_inner]
    rfl
  constructor
  · intro h y z
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    exact fun w => (he x y w z).mp (by rw [h])
  · intro h
    apply M.ext_act
    intro x y
    apply M.ext_pair
    exact fun w z => (he x y w z).mpr (by rw [h y z])

open scoped Pointwise in
theorem bicommutant_left {S : Set (E →L[ℝ] E)}
    (hs : ∀ s ∈ S, IsSelfAdjoint s)
    (h : ∀ s ∈ S, M.act s 1 * T = T * M.act s 1)
    {a : E →L[ℝ] E} (ha : a ∈ (StarAlgebra.adjoin ℝ S : Set (E →L[ℝ] E)).centralizer.centralizer) :
    M.act a 1 * T = T * M.act a 1 := by
  apply M.slice_commute.mpr
  intro y z
  symm
  apply ha
  intro b hb
  have he := StarAlgebra.adjoin_le_centralizer_centralizer ℝ S hb
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer] at he
  symm
  apply he
  intro s h'
  apply M.slice_commute.mp (h s _) y z
  rcases h' with h' | h'
  · exact h'
  · have hk := mem_star.mp h'
    have hu := (hs _ hk).star_eq
    rw [star_star] at hu
    exact hu.symm ▸ hk

theorem bicommutant_right {S : Set (E →L[ℝ] E)}
    (hs : ∀ s ∈ S, IsSelfAdjoint s)
    (h : ∀ s ∈ S, M.act 1 s * T = T * M.act 1 s)
    {a : E →L[ℝ] E} (ha : a ∈ (StarAlgebra.adjoin ℝ S : Set (E →L[ℝ] E)).centralizer.centralizer) :
    M.act 1 a * T = T * M.act 1 a := by
  rw [← M.reverse_act a]
  exact M.reverse.bicommutant_left hs (fun s hs' => by rw [reverse_act]; exact h s hs') ha

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

