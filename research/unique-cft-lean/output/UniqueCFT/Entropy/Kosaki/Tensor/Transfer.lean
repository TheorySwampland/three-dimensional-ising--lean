module

public import UniqueCFT.Entropy.Kosaki.Tensor
public import UniqueCFT.Entropy.Kosaki.Tensor.Row

/-! Transfer of finite simultaneous tests from product operators to a
joint centralizer. The test inputs must be elementary tensors. Unlike
an assertion about arbitrary test vectors, this follows directly from
the two orbit projections, one for each factor. -/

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
    {ι : Type*} [Fintype ι]

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_left (u : ι → E) (y : E) :
    M.pair (∑ i, u i) y = ∑ i, M.pair (u i) y :=
  map_sum (M.bilinear.flip y) _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_right (x : E) (v : ι → E) :
    M.pair x (∑ i, v i) = ∑ i, M.pair x (v i) :=
  map_sum (M.bilinear x) _ _

variable (u v : ι → E) (w : ι → F)
    (hz : ∀ a ∈ A, ∀ b ∈ B, ∑ i, ⟪M.pair (a (u i)) (b (v i)), w i⟫ = 0)

include hz

omit [CompleteSpace F] in
private theorem close_test (s t : Row.Tuple ι E) (hs : s ∈ Row.support A u)
    (ht : t ∈ Row.support B v) : ∑ i, ⟪M.pair (s i) (t i), w i⟫ = 0 := by
  have h₁ : Continuous (fun x : Row.Tuple ι E => ∑ i, ⟪M.pair (x i) (t i), w i⟫) :=
    continuous_finsetSum _ fun i _ => ((M.continuous_left (t i)).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => E) i).continuous).inner continuous_const
  refine closure_minimal ?_ (isClosed_eq h₁ continuous_const) hs
  rintro x ⟨a,ha,he⟩
  have h₂ : Continuous (fun y : Row.Tuple ι E => ∑ i, ⟪M.pair (x i) (y i), w i⟫) :=
    continuous_finsetSum _ fun i _ => ((M.continuous_right (x i)).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => E) i).continuous).inner continuous_const
  refine closure_minimal ?_ (isClosed_eq h₂ continuous_const) ht
  rintro y ⟨b,hb,hf⟩
  change ∑ i, ⟪M.pair (x i) (y i),w i⟫ = 0
  simp only [he,hf]
  exact hz a ha b hb

variable [DecidableEq ι]

private theorem column_test (j k : ι) (z : F) :
    ∑ i, ⟪M.act (Row.entry A u i j) (Row.entry B v i k) z, w i⟫ = 0 := by
  let R (i : ι) := M.act (Row.entry A u i j) (Row.entry B v i k)
  have he : ∑ i, star (R i) (w i) = 0 := by
    apply M.ext_pair
    intro x y
    rw [sum_inner, inner_zero_left]
    simp only [R, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, act_pair]
    simp_rw [real_inner_comm _ (w _)]
    exact M.close_test u v w hz _ _
      (Submodule.starProjection_apply_mem (Row.support A u).toSubmodule (Row.put j x))
      (Submodule.starProjection_apply_mem (Row.support B v).toSubmodule (Row.put k y))
  have hh := congrArg (fun y => ⟪z,y⟫) he
  simp only [inner_sum, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_zero_right] at hh
  exact hh

omit hz in
theorem commute_act
    (hx : ∀ a ∈ (A : Set (E →L[ℝ] E)).centralizer, M.act a 1 * T = T * M.act a 1)
    (hy : ∀ b ∈ (B : Set (E →L[ℝ] E)).centralizer, M.act 1 b * T = T * M.act 1 b)
    {a b : E →L[ℝ] E} (ha : a ∈ (A : Set (E →L[ℝ] E)).centralizer)
    (hb : b ∈ (B : Set (E →L[ℝ] E)).centralizer) :
    M.act a b * T = T * M.act a b := by
  have he : M.act a b = M.act a 1 * M.act 1 b := by rw [act_mul,mul_one,one_mul]
  rw [he, mul_assoc, hy b hb, ← mul_assoc, hx a ha, mul_assoc]

/-- Finite tests of product operators at pure inputs are sufficient
to test a member of the simultaneous centralizer. -/
theorem transfer
    (hx : ∀ a ∈ (A : Set (E →L[ℝ] E)).centralizer, M.act a 1 * T = T * M.act a 1)
    (hy : ∀ b ∈ (B : Set (E →L[ℝ] E)).centralizer, M.act 1 b * T = T * M.act 1 b) :
    ∑ i, ⟪T (M.pair (u i) (v i)), w i⟫ = 0 := by
  have he (i : ι) : T (M.pair (u i) (v i)) =
      ∑ j, ∑ k, M.act (Row.entry A u i j) (Row.entry B v i k) (T (M.pair (u j) (v k))) := by
    conv_lhs => rw [← Row.entry_sum A u i, ← Row.entry_sum B v i, sum_left, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_right,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_apply_eq_comp, M.commute_act hx hy (Row.entry_mem _ _ _ _)
      (Row.entry_mem _ _ _ _), mul_apply_eq_comp, act_pair]
  simp_rw [he, sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => M.column_test u v w hz j k _

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

