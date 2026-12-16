module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Derivative

/-! A jet of order n retains the coefficients from zero through n.
The quotient defining it has length n+1. Keeping this convention
fixed makes the loss of one order under differentiation explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Polynomial
open scoped Classical

abbrev Jet (F : Type) [Field F] (n : ℕ) :=
  F[X] ⧸ Ideal.span ({X^(n+1)} : Set F[X])

namespace Jet

variable {F : Type} [Field F] {n m : ℕ}

instance (F : Type) [Field F] (n : ℕ) : FiniteDimensional F (Jet F n) :=
  (monic_X_pow (R := F) (n+1)).finite_quotient

def mk (n : ℕ) : F[X] →ₐ[F] Jet F n := Ideal.Quotient.mkₐ F _

theorem mk_surjective (n : ℕ) : Function.Surjective (mk (F := F) n) :=
  Ideal.Quotient.mk_surjective

theorem mk_zero_iff (p : F[X]) : mk n p = 0 ↔ X^(n+1) ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem mk_eq_iff (p q : F[X]) : mk n p = mk n q ↔ X^(n+1) ∣ p-q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def t (F : Type) [Field F] (n : ℕ) : Jet F n := mk n X

@[simp] theorem t_nil (F : Type) [Field F] (n : ℕ) : (t F n)^(n+1) = 0 := by
  rw [t,←map_pow,mk_zero_iff]

theorem mk_C (n : ℕ) (c : F) : mk n (C c) = algebraMap F (Jet F n) c := rfl

def lift {R : Type} [CommRing R] [Algebra F R] (n : ℕ) (f : F[X] →ₐ[F] R)
    (h : f (X^(n+1)) = 0) : Jet F n →ₐ[F] R :=
  Ideal.Quotient.liftₐ _ f fun _ ha => by
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,h,zero_mul]

@[simp] theorem lift_mk {R : Type} [CommRing R] [Algebra F R] (n : ℕ) (f : F[X] →ₐ[F] R)
    (h : f (X^(n+1)) = 0) (p : F[X]) : lift n f h (mk n p) = f p := rfl

def constant (F : Type) [Field F] (n : ℕ) : Jet F n →ₐ[F] F :=
  lift n (aeval 0) (by rw [aeval_X_pow,zero_pow (Nat.succ_ne_zero _)])

@[simp] theorem constant_mk (n : ℕ) (p : F[X]) :
    constant F n (mk n p) = p.coeff 0 := by
  rw [constant,lift_mk,coeff_zero_eq_aeval_zero]

@[simp] theorem constant_t (F : Type) [Field F] (n : ℕ) : constant F n (t F n) = 0 := by
  rw [t,constant_mk,coeff_X_zero]

def truncate (h : m ≤ n) : Jet F n →ₐ[F] Jet F m :=
  lift n (mk m) ((mk_zero_iff _).mpr (pow_dvd_pow _ (Nat.succ_le_succ h)))

@[simp] theorem truncate_mk (h : m ≤ n) (p : F[X]) :
    truncate h (mk n p) = mk m p := rfl

theorem truncate_surjective (h : m ≤ n) : Function.Surjective (truncate (F := F) h) := by
  intro y
  obtain ⟨p,rfl⟩ := mk_surjective m y
  exact ⟨mk n p,rfl⟩

@[simp] theorem constant_truncate (h : m ≤ n) (x : Jet F n) :
    constant F m (truncate h x) = constant F n x := by
  obtain ⟨p,rfl⟩ := mk_surjective n x
  rw [truncate_mk,constant_mk,constant_mk]

abbrev project (n : ℕ) : Jet F (n+1) →ₐ[F] Jet F n := truncate (Nat.le_succ n)

theorem project_surjective (n : ℕ) : Function.Surjective (project (F := F) n) :=
  truncate_surjective _

theorem constant_dvd {x : Jet F n} : constant F n x = 0 ↔ t F n ∣ x := by
  constructor
  · obtain ⟨p,rfl⟩ := mk_surjective n x
    rw [constant_mk,←X_dvd_iff]
    exact map_dvd (mk n)
  rintro ⟨b,rfl⟩
  rw [map_mul,constant_t,zero_mul]

theorem project_killed {x y : Jet F (n+1)} (hx : constant F (n+1) x = 0)
    (hy : project n y = 0) : x*y = 0 := by
  obtain ⟨p,rfl⟩ := mk_surjective (n+1) x
  obtain ⟨q,rfl⟩ := mk_surjective (n+1) y
  rw [constant_mk,←X_dvd_iff] at hx
  rw [project,truncate_mk,mk_zero_iff] at hy
  rw [←map_mul,mk_zero_iff,pow_succ']
  exact mul_dvd_mul hx hy

theorem zero_order (x : Jet F 0) : algebraMap F (Jet F 0) (constant F 0 x) = x := by
  obtain ⟨p,rfl⟩ := mk_surjective 0 x
  rw [constant_mk,←mk_C,mk_eq_iff,pow_one,X_dvd_iff,coeff_sub,coeff_C_zero,sub_self]

end Jet
end UniqueCFT.Rigidity.Arc
end
