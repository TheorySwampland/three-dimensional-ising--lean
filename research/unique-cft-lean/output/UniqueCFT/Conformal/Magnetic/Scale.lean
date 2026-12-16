module

public import UniqueCFT.Conformal.Magnetic.Dimension
public import UniqueCFT.Conformal.Magnetic.Orbit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A common scaling law for the heated magnetic point

The scalar coefficient is independent of the positive heat parameter.
The extraction of its limit only needs one nonzero heat vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {ψ v : ℝ → E} {Δ r : ℝ}

/-- Integrate the relation at the level of the Hilbert vectors, without
differentiating a group applied to a variable vector. -/
theorem orbit_scale (hd : ∀ r : ℝ, 0 < r → HasDerivAt ψ (v r) r)
    (hu : ∀ r : ℝ, 0 < r → HasDerivAt (fun t => U.U t (ψ r)) (r • v r + Δ • ψ r) 0)
    (hr : 0 < r) (t : ℝ) :
    U.U t (ψ r) = exp (t * Δ) • ψ (exp t * r) := by
  let f (s : ℝ) := exp (s * Δ) • ψ (exp s * r)
  let w (s : ℝ) := exp (s * Δ) • ((exp s * r) • v (exp s * r) + Δ • ψ (exp s * r))
  have h (s : ℝ) : HasDerivAt f (w s) s := by
    have h₁ := ((hasDerivAt_id' s).mul_const Δ).exp
    have h₂ := (hd _ (mul_pos (exp_pos s) hr)).scomp s ((hasDerivAt_exp s).mul_const r)
    have hh := h₁.smul h₂
    change HasDerivAt f _ _ at hh
    simpa only [w, Function.comp_apply, id_eq, one_mul, smul_add, smul_smul] using hh
  have hh (s : ℝ) : HasDerivAt (fun a => U.U a (f s)) (w s) 0 := by
    refine ((hu _ (mul_pos (exp_pos s) hr)).const_smul (exp (s * Δ))).congr_of_eventuallyEq ?_
    exact .of_forall fun a => ((U.U a).restrictScalars ℝ).map_smul _ _
  simpa only [f, zero_mul, exp_zero, one_mul, one_smul] using orbit_curve h hh t

variable {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → ℝ}

/-- An asymptotic relation in the graph of the dilation generator.
The two approximations are allowed to differ, as a real time average
of a local field differs from the local field itself. -/
def Approximation (U : OneParameterUnitaryGroup E) (l : Filter ι)
    (a : ι → ℝ) (x d : E) : Prop :=
  ∃ X Y Z : ι → E, Tendsto X l (𝓝 x) ∧ Tendsto Z l (𝓝 x) ∧
    (∀ᶠ i in l, HasDerivAt (fun t => U.U t (X i)) (Y i) 0) ∧
    Tendsto (fun i => Y i - a i • Z i) l (𝓝 d)

theorem Approximation.limit {x d : E} (h : Approximation U l a x d) (hn : x ≠ 0) :
    ∃ Δ : ℝ, Tendsto a l (𝓝 Δ) := by
  obtain ⟨_, _, _, hx, hz, hd, hr⟩ := h
  exact dimension_limit hx hz hn hd hr

theorem Approximation.derivative {x d : E}
    (h : Approximation U l a x d) (ha : Tendsto a l (𝓝 Δ)) :
    HasDerivAt (fun t => U.U t x) (d + Δ • x) 0 := by
  obtain ⟨X, Y, Z, hx, hz, hd, hr⟩ := h
  refine orbit_closed hx ?_ hd
  simpa only [sub_add_cancel] using hr.add (ha.smul hz)

theorem exists_common_dimension
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt ψ (v r) r)
    (hu : ∀ r : ℝ, 0 < r → Approximation U l a (ψ r) (r • v r))
    (hn : ψ r ≠ 0) (hr : 0 < r) :
    ∃ Δ : ℝ, Tendsto a l (𝓝 Δ) ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      U.U t (ψ r) = exp (t * Δ) • ψ (exp t * r) := by
  obtain ⟨d, h⟩ := (hu r hr).limit hn
  exact ⟨d, h, fun _ hp => orbit_scale hd (fun _ hx => (hu _ hx).derivative h) hp⟩

end UniqueCFT.Magnetic
end
