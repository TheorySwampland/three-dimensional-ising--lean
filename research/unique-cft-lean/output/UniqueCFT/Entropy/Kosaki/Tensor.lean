module

public import UniqueCFT.Entropy.Kosaki.Tensor.Basic

/-! Bounded operators on each factor act on every concrete real
Hilbert tensor product. The action is uniquely determined by its
values on elementary tensors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

namespace TensorModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (M : TensorModel E F)

def embed : E ⊗[ℝ] E →ₗ[ℝ] F := TensorProduct.lift M.bilinear

theorem embed_pair (x y : E) : M.embed (x ⊗ₜ[ℝ] y) = M.pair x y := rfl

theorem embed_inner (x y : E ⊗[ℝ] E) : ⟪M.embed x,M.embed y⟫ = ⟪x,y⟫ := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
  | tmul u v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, inner_add_right, inner_add_right, ha, hb]
    | tmul a b => rw [embed_pair, embed_pair, M.inner_pair, TensorProduct.inner_tmul]

theorem embed_norm (x : E ⊗[ℝ] E) : ‖M.embed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, M.embed_inner]
  exact real_inner_self_eq_norm_sq x

theorem embed_dense : DenseRange M.embed := by
  have he : Submodule.span ℝ {u | ∃ a b, u = M.pair a b} ≤ M.embed.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,rfl⟩
    exact ⟨a ⊗ₜ[ℝ] b,rfl⟩
  intro x
  exact closure_mono (show (Submodule.span ℝ {u | ∃ a b, u = M.pair a b} : Set F) ⊆
    Set.range M.embed from he) (show x ∈ (Submodule.span ℝ {u | ∃ a b, u = M.pair a b}).topologicalClosure
      by rw [M.total]; trivial)

theorem ext_act {S T : F →L[ℝ] F} (h : ∀ a b, S (M.pair a b) = T (M.pair a b)) : S = T := by
  apply ContinuousLinearMap.ext
  have hh : S ∘ M.embed = T ∘ M.embed := by
    funext x
    simp only [Function.comp_apply]
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul u v => exact h u v
  exact congrFun (M.embed_dense.equalizer S.continuous T.continuous hh)

variable [CompleteSpace F]

def act (a b : E →L[ℝ] E) : F →L[ℝ] F :=
  (M.embed.comp (TensorProduct.mapL a b).toLinearMap).extendOfNorm M.embed

omit [CompleteSpace F] in
private theorem act_bound (a b : E →L[ℝ] E) (u : E ⊗[ℝ] E) :
    ‖M.embed.comp (TensorProduct.mapL a b).toLinearMap u‖ ≤ ‖a‖ * ‖b‖ * ‖M.embed u‖ := by
  rw [LinearMap.comp_apply, embed_norm, embed_norm]
  exact (TensorProduct.mapL a b).le_of_opNorm_le (TensorProduct.norm_mapL_le a b) u

theorem act_pair (a b : E →L[ℝ] E) (x y : E) :
    M.act a b (M.pair x y) = M.pair (a x) (b y) := by
  rw [act, ← embed_pair, LinearMap.extendOfNorm_eq M.embed_dense ⟨_, M.act_bound a b⟩]
  rfl

theorem act_norm (a b : E →L[ℝ] E) : ‖M.act a b‖ ≤ ‖a‖ * ‖b‖ :=
  LinearMap.opNorm_extendOfNorm_le M.embed_dense (by positivity) (M.act_bound a b)

theorem act_one : M.act 1 1 = 1 := by
  apply M.ext_act
  intro x y
  rw [act_pair]
  rfl

theorem act_mul (a b c d : E →L[ℝ] E) :
    M.act a b * M.act c d = M.act (a*c) (b*d) := by
  apply M.ext_act
  intro x y
  rw [mul_apply_eq_comp, act_pair, act_pair, act_pair]
  rfl

theorem act_star [CompleteSpace E] (a b : E →L[ℝ] E) :
    star (M.act a b) = M.act (star a) (star b) := by
  apply M.ext_act
  intro x y
  apply M.ext_pair
  intro u v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    act_pair, act_pair, inner_pair, inner_pair, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

