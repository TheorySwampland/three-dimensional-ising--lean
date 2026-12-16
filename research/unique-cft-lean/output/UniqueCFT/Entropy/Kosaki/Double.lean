module

public import UniqueCFT.Entropy.Kosaki.Density
public import UniqueCFT.Entropy.Kosaki.Quadratic
public import UniqueCFT.Entropy.Mutual.Definition
import Mathlib.Tactic.Ring

/-! A two-copy vacuum realizes the exact product of the two true marginals.
Both quadratic terms and the physical linear term now act on the same
orthogonal sum of finite fibers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Fiber

open Matrix Mutual ContinuousLinearMap
open scoped Kronecker RealInnerProductSpace

variable {U V W A B C R : Type*}

/-- The spectator consists of the unused interior, the opposite boundary
and the auxiliary record from each independent copy. -/
abbrev Spectator (U V A B R : Type*) := (V × B × R) × (U × A × R)

/-- Bring the left boundary of the first copy and the right boundary
of the second copy to the front. -/
def doubleEquiv :
    ((A × B) × Spectator U V A B R) ≃ (V × (A × B) × R) × (U × (A × B) × R) where
  toFun
    | ((a, b), (v, b', r), u, a', s) => ((v, (a, b'), r), u, (a', b), s)
  invFun
    | ((v, (a, b'), r), u, (a', b), s) => ((a, b), (v, b', r), u, a', s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product of two independent copies of an arbitrary amplitude. -/
def productAmplitude (e : C ≃ (V × W) × (U × W)) (a : W → U × V → ℝ)
    (c : C) (x : U × V) : ℝ :=
  a (e c).1.2 (x.1, (e c).1.1) * a (e c).2.2 ((e c).2.1, x.2)

variable [Fintype U] [Fintype V] [Fintype W] [Fintype C]

theorem product_density (e : C ≃ (V × W) × (U × W)) (a : W → U × V → ℝ) :
    density (productAmplitude e a) = product (density a) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [density_apply, product, kronecker_apply, traceRight_apply, traceLeft_apply]
  let f (v : V × W) := a v.2 (i, v.1) * a v.2 (k, v.1)
  let g (u : U × W) := a u.2 (u.1, j) * a u.2 (u.1, l)
  calc
    _ = ∑ c : C, f (e c).1 * g (e c).2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold productAmplitude f g
      ring
    _ = ∑ z : (V × W) × (U × W), f z.1 * g z.2 :=
      e.sum_comp (fun z => f z.1 * g z.2)
    _ = (∑ v, f v) * ∑ u, g u := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, f, g, density_apply]

variable [DecidableEq U] [DecidableEq V]

theorem product_trace (e : C ≃ (V × W) × (U × W)) (a : W → U × V → ℝ)
    (X : Matrix (U × V) (U × V) ℝ) :
    (product (density a) * X).trace =
      ⟪vector (productAmplitude e a), act C X (vector (productAmplitude e a))⟫ := by
  rw [← product_density e, trace_density_mul]

theorem product_range (e : C ≃ (V × W) × (U × W)) (a : W → U × V → ℝ)
    (X : Matrix (U × V) (U × V) ℝ) :
    rangePair (product (density a)) X X =
      ‖adjoint (act C X) (vector (productAmplitude e a))‖ ^ 2 := by
  rw [rangePair, product_trace e, act_mul, act_transpose, ContinuousLinearMap.comp_apply,
    ← adjoint_inner_left, real_inner_self_eq_norm_sq]

variable [Fintype B] [Fintype R] [DecidableEq B]

theorem joint_domain {p : B × R → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (g : B → U → ℝ) {c : B → C → ℝ} (hc : ∀ b, ∑ j, c b j ^ 2 = 1)
    (D : B × R → U → ℝ) (X : Matrix U U ℝ) :
    domainPair (density (amplitude p g D)) X X =
      weightedPair p ((adjoint (act (B × C) X)).comp (act (B × C) X))
        (recordVector g c D) (recordVector g c D) := by
  rw [domainPair, joint_trace hp g hc, act_mul, act_transpose]

end UniqueCFT.Entropy.Kosaki.Fiber
end
