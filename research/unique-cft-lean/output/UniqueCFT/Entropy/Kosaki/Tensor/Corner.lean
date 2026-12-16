module

public import UniqueCFT.Entropy.Kosaki.Tensor.Transfer
public import UniqueCFT.Entropy.Kosaki.Tensor.Full

/-! On each pair of full corners the product operators are symmetric.
This turns the commutation test into a linear relation evaluated at
only two elementary input vectors. -/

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

private theorem pairing (C D Y : F →L[ℝ] F) (x z : F) :
    ⟪(star (C * D) * Y) z,x⟫ = ⟪(Y * (C * D)) z,x⟫ ↔
    ⟪D x,star C (Y z)⟫ + ⟪D z,-star C (star Y x)⟫ = 0 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm _ (Y z),
    mul_apply_eq_comp, mul_apply_eq_comp, inner_neg_right, ← sub_eq_add_neg, sub_eq_zero,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

theorem transfer_sandwich
    (hx : ∀ a ∈ (A : Set (E →L[ℝ] E)).centralizer, M.act a 1 * T = T * M.act a 1)
    (hy : ∀ b ∈ (B : Set (E →L[ℝ] E)).centralizer, M.act 1 b * T = T * M.act 1 b)
    (C Y : F →L[ℝ] F) (a b : E →L[ℝ] E)
    (h : ∀ p ∈ A, ∀ q ∈ B, star (C * (M.act p q * M.act a b)) * Y =
      Y * (C * (M.act p q * M.act a b))) :
    star (C * (T * M.act a b)) * Y = Y * (C * (T * M.act a b)) := by
  apply M.ext_act
  intro u v
  apply M.ext_pair
  intro x y
  let s : Bool → E := fun i => if i then a x else a u
  let t : Bool → E := fun i => if i then b y else b v
  let w : Bool → F := fun i => if i then star C (Y (M.pair u v))
    else -star C (star Y (M.pair x y))
  have hz (p : F →L[ℝ] F) :
      ⟪(star (C * (p * M.act a b)) * Y) (M.pair u v), M.pair x y⟫ =
        ⟪(Y * (C * (p * M.act a b))) (M.pair u v), M.pair x y⟫ ↔
      ∑ i, ⟪p (M.pair (s i) (t i)), w i⟫ = 0 := by
    rw [pairing, mul_apply_eq_comp, mul_apply_eq_comp, act_pair, act_pair, Fintype.sum_bool]
    rfl
  apply (hz T).mpr
  refine M.transfer s t w ?_ hx hy
  intro p hp q hq
  have he := (hz (M.act p q)).mp (by rw [h p hp q hq])
  simp only [act_pair] at he
  exact he

theorem corner_commute (P : FullCorner A) (Q : FullCorner B)
    (hx : ∀ a ∈ (A : Set (E →L[ℝ] E)).centralizer, M.act a 1 * T = T * M.act a 1)
    (hy : ∀ b ∈ (B : Set (E →L[ℝ] E)).centralizer, M.act 1 b * T = T * M.act 1 b)
    {a b c d : E →L[ℝ] E} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    {Y : F →L[ℝ] F}
    (hY : ∀ p ∈ A, ∀ q ∈ B, M.act p q * Y = Y * M.act p q) :
    star (M.act (P.proj*a) (Q.proj*b) * (T * M.act (c*P.proj) (d*Q.proj))) * Y =
      Y * (M.act (P.proj*a) (Q.proj*b) * (T * M.act (c*P.proj) (d*Q.proj))) := by
  apply M.transfer_sandwich hx hy
  intro p hp q hq
  have he : ∀ x y z r : E →L[ℝ] E, x*y*(z*(r*x)) = x*(y*z*r)*x := by
    intros
    simp only [mul_assoc]
  rw [act_mul,act_mul,he P.proj a p c,he Q.proj b q d,act_star,
    (P.symmetric _ (mul_mem (mul_mem ha hp) hc)).star_eq,
    (Q.symmetric _ (mul_mem (mul_mem hb hq) hd)).star_eq]
  exact hY _ (mul_mem (mul_mem P.mem (mul_mem (mul_mem ha hp) hc)) P.mem)
    _ (mul_mem (mul_mem Q.mem (mul_mem (mul_mem hb hq) hd)) Q.mem)

end TensorModel
end UniqueCFT.Entropy.Kosaki
end

