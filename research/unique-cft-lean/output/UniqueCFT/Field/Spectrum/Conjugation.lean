module

public import UniqueCFT.Field.GNS.Symmetry

/-! A conjugating involution on real letters extends uniquely as an
antiunitary on the GNS completion. The order of the letters is preserved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Family

open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} {m : Family X} {σ : X → X}

structure Conjugating (m : Family X) (σ : X → X) : Prop where
  moment : ∀ u, m.moment (u.map σ) = conj (m.moment u)
  involutive : Function.Involutive σ

namespace Conjugating

def polynomial (m : Family X) (σ : X → X) : (List X →₀ ℂ) →ₗ⋆[ℂ] m.Space where
  toFun p := p.sum fun u z => conj z • m.vector (u.map σ)
  map_add' p q := by
    rw [Finsupp.sum_add_index'] <;> simp [map_add, add_smul]
  map_smul' z p := by
    rw [Finsupp.sum_smul_index]
    · simp only [Finsupp.smul_sum, map_mul, mul_smul]
    · simp

theorem polynomial_single (m : Family X) (σ : X → X) (u : List X) (z : ℂ) :
    polynomial m σ (.single u z) = conj z • m.vector (u.map σ) :=
  by
    change (Finsupp.single u z).sum (fun v c => conj c • m.vector (v.map σ)) = _
    rw [Finsupp.sum_single_index (by simp)]

variable (h : m.Conjugating σ)

include h in
theorem polynomial_inner (p q : List X →₀ ℂ) :
    ⟪polynomial m σ p,polynomial m σ q⟫_ℂ = conj ⟪m.lift p,m.lift q⟫_ℂ := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr => simp only [map_add, inner_add_left, hp, hr]
  | single u c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr => simp only [map_add, inner_add_right, hq, hr]
    | single v d =>
      simp only [polynomial_single, m.lift_single, inner_smul_left, inner_smul_right,
        m.inner_vector, ← List.map_reverse, ← List.map_append, h.moment, map_mul]

include h in
theorem polynomial_norm (p : List X →₀ ℂ) : ‖polynomial m σ p‖ = ‖m.lift p‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h.polynomial_inner]
  rfl

def anti : m.Space →ₗᵢ⋆[ℂ] m.Space :=
  (polynomial m σ).extendOfIsometry m.dense_lift h.polynomial_norm

theorem anti_vector (u : List X) : h.anti (m.vector u) = m.vector (u.map σ) := by
  change h.anti (m.lift (.single u 1)) = _
  rw [anti, LinearMap.extendOfIsometry_eq, polynomial_single, map_one, one_smul]

theorem anti_twice (x : m.Space) : h.anti (h.anti x) = x := by
  refine m.dense_lift.induction ?_
    (isClosed_eq (h.anti.continuous.comp h.anti.continuous) continuous_id) x
  rintro _ ⟨p,rfl⟩
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single u z =>
    have he : σ ∘ σ = id := funext h.involutive
    simp only [m.lift_single, map_smulₛₗ, h.anti_vector, List.map_map, he,
      List.map_id, starRingEnd_self_apply]

def map : m.Space ≃ₗᵢ⋆[ℂ] m.Space where
  toLinearEquiv := {
    h.anti.toLinearMap with
    invFun := h.anti
    left_inv := h.anti_twice
    right_inv := h.anti_twice }
  norm_map' := h.anti.norm_map

theorem map_vector (u : List X) : h.map (m.vector u) = m.vector (u.map σ) := h.anti_vector u

theorem map_twice (x : m.Space) : h.map (h.map x) = x := h.anti_twice x

end Conjugating
end UniqueCFT.GNS.Family
end
