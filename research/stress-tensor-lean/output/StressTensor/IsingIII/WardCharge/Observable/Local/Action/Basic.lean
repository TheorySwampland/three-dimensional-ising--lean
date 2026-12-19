module

public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Local commutators on a common invariant domain. Taking the two
vacuum pairings together allows passage through a closed real subspace.
All derivatives below are derivatives of unitary orbits in the ambient
Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ E} {Ω ξ η : D}
    {Q P P' A A' F F' B B' : Module.End ℂ D}

/-- Adjointness on the common domain, with the inner product linear in
the second argument. Neither operator needs to be bounded. -/
def Paired (A A' : Module.End ℂ D) : Prop :=
  ∀ x y : D, ⟪(x : E), (A y : E)⟫_ℂ = ⟪(A' x : E), (y : E)⟫_ℂ

theorem Paired.symm (h : Paired A A') : Paired A' A := by
  intro x y
  simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (h y x)).symm

theorem Paired.mul (ha : Paired A A') (hb : Paired B B') : Paired (A * B) (B' * A') := by
  intro x y
  exact (ha x (B y)).trans (hb (A' x) y)

/-- The real-time infinitesimal action of a local charge. -/
def variation (Q A : Module.End ℂ D) : Module.End ℂ D :=
  Complex.I • (Q * A - A * Q)

theorem variation_apply (Q A : Module.End ℂ D) (x : D) :
    (variation Q A x : E) = Complex.I • ((Q (A x) : E) - (A (Q x) : E)) := rfl

theorem variation_mul (Q A B : Module.End ℂ D) :
    variation Q (A * B) = variation Q A * B + A * variation Q B := by
  ext x
  simp only [variation, mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, map_smul, map_sub, smul_sub]
  abel

theorem variation_paired (hq : Paired Q Q) (ha : Paired A A') :
    Paired (variation Q A) (variation Q A') := by
  intro x y
  rw [variation_apply, variation_apply, inner_smul_right, inner_smul_left,
    Complex.conj_I, inner_sub_right, inner_sub_left, hq, ha, ha, hq]
  ring

/-- This is the vacuum identity needed on the adjoint product of a
magnetic test word and the arbitrary word. -/
theorem skew_of_pair (hq : Paired Q Q) (hp : Paired P P') (ha : Paired A A')
    (he : ⟪(Q Ω : E), (P' (A Ω) : E)⟫_ℂ = ⟪(A' (P Ω) : E), (Q Ω : E)⟫_ℂ) :
    ⟪(P Ω : E), (variation Q A Ω : E)⟫_ℂ =
      -⟪(variation Q P Ω : E), (A Ω : E)⟫_ℂ := by
  rw [variation_apply, variation_apply, inner_smul_right, inner_smul_left,
    Complex.conj_I, inner_sub_right, inner_sub_left, hq (P Ω) (A Ω), ha (P Ω) (Q Ω),
    ← hp.symm (Q Ω) (A Ω), he, neg_mul, neg_neg]

/-- A vacuum expectation of a local variation vanishes exactly when the
charge applied to the vacuum has matching pairings on the two graphs. -/
theorem vacuum_zero_iff (hq : Paired Q Q) (ha : Paired A A') :
    ⟪(Ω : E), (variation Q A Ω : E)⟫_ℂ = 0 ↔
      ⟪(Q Ω : E), (A Ω : E)⟫_ℂ = ⟪(A' Ω : E), (Q Ω : E)⟫_ℂ := by
  rw [variation_apply, inner_smul_right, inner_sub_right, hq Ω (A Ω), ha Ω (Q Ω),
    mul_eq_zero, or_iff_right Complex.I_ne_zero, sub_eq_zero]

variable [CompleteSpace E] {U : OneParameterUnitaryGroup E}

/-- The derivative of the scalar orbit of a vacuum word is zero when
the group fixes the vacuum. -/
theorem orbit_vacuum_zero {x y u : E} (hu : ∀ t, U.U t u = u)
    (hd : HasDerivAt (fun t => U.U t x) y 0) : ⟪u,y⟫_ℂ = 0 := by
  have he (t : ℝ) : ⟪u,U.U t x⟫_ℂ = ⟪u,x⟫_ℂ := by
    calc
      _ = ⟪U.U t u,U.U t x⟫_ℂ := by rw [hu]
      _ = _ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change ⟪u, ((U.U t).adjoint.comp (U.U t)) x⟫_ℂ = _
        rw [U.unitary_left]
        rfl
  have h := (hasDerivAt_const (0 : ℝ) u).inner ℂ hd
  simp only [he, inner_zero_left, add_zero] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The geometric weak derivative uses two genuine orbits and a fixed
adjoint pairing. Its definition does not involve the local charge. -/
def weakOrbit (U : OneParameterUnitaryGroup E) (F F' : Module.End ℂ D)
    (ξ η : D) (s : ℝ) : ℂ :=
  ⟪(ξ : E), U.U s (F η : E)⟫_ℂ - ⟪(F' ξ : E), U.U s (η : E)⟫_ℂ

/-- The product rule cancels the variation of the spectator word.
No derivative of a local operator on a moving vector is required. -/
theorem weakOrbit_derivative (hf : Paired F F')
    (hfb : HasDerivAt (fun s => U.U s ((F * B) Ω : E)) (variation Q (F * B) Ω : E) 0)
    (hb : HasDerivAt (fun s => U.U s (B Ω : E)) (variation Q B Ω : E) 0)
    (ξ : D) :
    HasDerivAt (weakOrbit U F F' ξ (B Ω)) ⟪(ξ : E), (variation Q F (B Ω) : E)⟫_ℂ 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (ξ : E)).inner ℂ hfb).sub
    ((hasDerivAt_const (0 : ℝ) (F' ξ : E)).inner ℂ hb)
  refine h.congr_deriv ?_
  simp only [inner_zero_left, add_zero, variation_mul, LinearMap.add_apply,
    mul_apply_eq_comp, Submodule.coe_add, inner_add_right]
  rw [hf ξ (variation Q B Ω), add_sub_cancel_right]

end StressTensor.IsingIII.WardCharge.Observable.Local
end
