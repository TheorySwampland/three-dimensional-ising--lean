module

public import UniqueCFT.Analysis.Rigidity.Arc.Jet
import Mathlib.LinearAlgebra.Isomorphisms

/-! Differentiation on a jet of positive order loses exactly one
order. The discarded relation differentiates to a multiple of the
relation defining the target. In characteristic zero the derivative
and the constant term distinguish all jets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.Jet

open Polynomial
open scoped Classical

variable {F : Type} [Field F] {n : ℕ}

theorem lowers (n : ℕ) :
    LinearMap.ker (mk (F := F) (n+1)).toLinearMap ≤
      LinearMap.ker ((mk n).toLinearMap.comp derivative) := by
  intro p hp
  change mk (n+1) p = 0 at hp
  change mk n (derivative p) = 0
  rw [mk_zero_iff,X_pow_dvd_iff] at hp ⊢
  intro k hk
  rw [coeff_derivative,hp _ (Nat.succ_lt_succ hk),zero_mul]

def dot (n : ℕ) : Jet F (n+1) →ₗ[F] Jet F n :=
  LinearMap.liftOfSurjective (f := (mk (F := F) (n+1)).toLinearMap)
    (mk_surjective (n+1)) ⟨(mk n).toLinearMap.comp derivative,lowers n⟩

@[simp] theorem dot_mk (n : ℕ) (p : F[X]) :
    dot n (mk (n+1) p) = mk n (derivative p) :=
  LinearMap.equivOfSurjective_apply (f := (mk (F := F) (n+1)).toLinearMap)
    (mk_surjective (n+1)) (lowers n) (m := p)

@[simp] theorem dot_t (F : Type) [Field F] (n : ℕ) : dot n (t F (n+1)) = 1 := by
  rw [t,dot_mk,derivative_X,map_one]

theorem dot_mul (x y : Jet F (n+1)) :
    dot n (x*y) = dot n x * project n y + project n x * dot n y := by
  obtain ⟨p,rfl⟩ := mk_surjective _ x
  obtain ⟨q,rfl⟩ := mk_surjective _ y
  rw [←map_mul,dot_mk,derivative_mul,map_add,map_mul,map_mul,dot_mk,dot_mk,
    project,truncate_mk,truncate_mk]

theorem constant_dot [CharZero F] {x : Jet F (n+1)} (hc : constant F (n+1) x = 0)
    (hd : dot n x = 0) : x = 0 := by
  obtain ⟨p,rfl⟩ := mk_surjective _ x
  rw [constant_mk] at hc
  rw [dot_mk,mk_zero_iff,X_pow_dvd_iff] at hd
  rw [mk_zero_iff,X_pow_dvd_iff]
  intro k hk
  cases k with
  | zero => exact hc
  | succ j =>
    have hh := hd j (Nat.lt_of_succ_lt_succ hk)
    rw [coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by
      rw [←Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))

theorem separate [CharZero F] {x : Jet F (n+1)} (hp : project n x = 0)
    (hd : dot n x = 0) : x = 0 := by
  refine constant_dot ?_ hd
  rw [←constant_truncate (Nat.le_succ n),←show project n = truncate (F := F) (Nat.le_succ n)
    from rfl,hp,map_zero]

end UniqueCFT.Rigidity.Arc.Jet
end
