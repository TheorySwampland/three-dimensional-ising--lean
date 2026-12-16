module

public import UniqueCFT.Conformal.Diamond.Geometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! After subtracting a fixed quadratic polynomial, the two endpoint
expressions for a diamond give the finite-difference Killing equation.
All identities may be applied to a single common-domain vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Geometry.Killing
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine dependence on inverse proper length, read from either endpoint.
The second argument of K is the displacement from the lower vertex. -/
def Endpoint (U : Set (Point 2)) (L : ℝ) (K : Point 2 → Point 2 → E)
    (D : E) (P : Point 2 →ₗ[ℝ] E) (Q : Point 2 →ₗ[ℝ] (Point 2 → E)) : Prop :=
  ∀ x n : Point 2, n ∈ U → minkowski n n = 1 → ∀ l : ℝ, 0 < l → L < l →
    K x (l • n) = D - P x - (2/l) • Q n x ∧
    K x (l • n) = -D + P (x + l • n) - (2/l) • Q n (x + l • n)

/-- The particular quadratic solution, linear in the displacement. -/
def polynomial (D : E) (P : Point 2 →ₗ[ℝ] E) : Point 2 →ₗ[ℝ] (Point 2 → E) where
  toFun a x := -(minkowski a x • D) + minkowski a x • P x - (minkowski x x / 2) • P a
  map_add' a b := by
    funext x
    simp only [Pi.add_apply, minkowski_add, map_add]
    module
  map_smul' t a := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, minkowski_smul, map_smul]
    module

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {Q : Point 2 →ₗ[ℝ] (Point 2 → E)}

@[simp] theorem polynomial_apply (D : E) (P : Point 2 →ₗ[ℝ] E) (a x : Point 2) :
    polynomial D P a x =
      -(minkowski a x • D) + minkowski a x • P x - (minkowski x x / 2) • P a := rfl

theorem polynomial_difference (D : E) (P : Point 2 →ₗ[ℝ] E) (a x : Point 2) :
    polynomial D P a (x+a) - polynomial D P a x =
      -(minkowski a a • D) + minkowski a a • P x + (minkowski a a / 2) • P a := by
  have h (z : Point 2) : minkowski z (x+a) = minkowski z x + minkowski z a := by
    rw [minkowski_comm, minkowski_add, minkowski_comm x, minkowski_comm a z]
  simp only [polynomial_apply, map_add, h, minkowski_add, minkowski_comm x a]
  module

/-- The two readings have opposite intercepts and the same slope
function, yielding the translation difference of the slope. -/
theorem Endpoint.difference (he : Endpoint U L K D P Q) (x : Point 2)
    {a : Point 2} (ha : a ∈ longCone U L) :
    Q a (x+a) - Q a x =
      -(minkowski a a • D) + minkowski a a • P x + (minkowski a a / 2) • P a := by
  obtain ⟨n, hn, hn', l, hl, hl', rfl⟩ := ha
  obtain ⟨h₁, h₂⟩ := he x n hn hn' l hl hl'
  have h : (2/l) • (Q n (x+l • n) - Q n x) = -D + P (x+l • n) - (D-P x) := by
    linear_combination (norm := module) h₂ - h₁
  have ht := congrArg (fun w => (l^2 / 2) • w) h
  rw [smul_smul, show l ^ 2 / 2 * (2 / l) = l by field_simp, map_add, map_smul] at ht
  simp only [map_smul, Pi.smul_apply, minkowski_diag_smul, hn', mul_one]
  rw [← smul_sub, ht]
  module

/-- The residual has no change when translated along its own axis. -/
theorem Endpoint.invariant (he : Endpoint U L K D P Q) :
    Invariant (longCone U L) (Q - polynomial D P) := by
  intro a ha x
  simp only [LinearMap.sub_apply, Pi.sub_apply]
  have h := (he.difference x ha).trans (polynomial_difference D P a x).symm
  linear_combination (norm := module) h

/-- The only undetermined term is an alternating bilinear form. -/
theorem Endpoint.decomposition (he : Endpoint U L K D P Q) (hu : U ∈ 𝓝 time) :
    ∃ A : Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] E, (∀ a, A a a = 0) ∧
      ∀ a x, Q a x = Q a 0 + polynomial D P a x + A a x := by
  obtain ⟨A, hA, _, hQ⟩ := he.invariant.decomposition (thick_longCone hu L)
  refine ⟨A, hA, fun a x => ?_⟩
  have h := hQ a x
  simp only [LinearMap.sub_apply, Pi.sub_apply] at h
  have hz : polynomial D P a 0 = 0 := by simp [minkowski]
  rw [hz] at h
  linear_combination (norm := module) h

end UniqueCFT.Diamond
end
