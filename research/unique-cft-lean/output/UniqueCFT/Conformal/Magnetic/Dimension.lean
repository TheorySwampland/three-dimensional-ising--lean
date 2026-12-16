module

public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Identifying the magnetic dimension from a single heated point

The derivative of a sequence of unitary orbits is a real multiple
of a second approximation to the same vector, up to a converging
remainder. No convergence rate relating the two is needed. A fixed member
of the sequence itself is an admissible test vector. This determines
the limit of the multipliers even without a prior bound on them.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E}

theorem pair_orbit (U : OneParameterUnitaryGroup E) (u v : E) (t : ℝ) :
    ⟪U.U t u, U.U t v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h : (U.U t).adjoint (U.U t v) = v := by
    change ((U.U t).adjoint.comp (U.U t)) v = v
    rw [U.unitary_left]
    rfl
  rw [← ContinuousLinearMap.adjoint_inner_right, h]

theorem pair_derivative {x y u v : E}
    (hx : HasDerivAt (fun t => U.U t x) u 0) (hy : HasDerivAt (fun t => U.U t y) v 0) :
    ⟪x, v⟫_ℂ = -⟪u, y⟫_ℂ := by
  have hd := HasDerivAt.inner ℂ hx hy
  simp only [pair_orbit, U.zero, one_apply_eq_self] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

variable {ι : Type*} {l : Filter ι} [l.NeBot] {X Y Z : ι → E} {a : ι → ℝ} {x d : E}

theorem dimension_limit (hx : Tendsto X l (𝓝 x)) (hz : Tendsto Z l (𝓝 x)) (hn : x ≠ 0)
    (hd : ∀ᶠ i in l, HasDerivAt (fun t => U.U t (X i)) (Y i) 0)
    (hr : Tendsto (fun i => Y i - a i • Z i) l (𝓝 d)) :
    ∃ Δ : ℝ, Tendsto a l (𝓝 Δ) := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have hp : Tendsto (fun i => ⟪X i, x⟫_ℝ) l (𝓝 (‖x‖^2)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      hx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))
  obtain ⟨j, hj, hj'⟩ := (hd.and (hp.eventually_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))).exists
  have h1 := (tendsto_const_nhds (x := X j)).inner (𝕜 := ℝ) hz
  have h2 := (tendsto_const_nhds (x := Y j)).inner (𝕜 := ℝ) hx
  have h3 := (tendsto_const_nhds (x := X j)).inner (𝕜 := ℝ) hr
  refine ⟨_, (((h2.neg).sub h3).div h1 hj').congr' ?_⟩
  filter_upwards [hd, h1.eventually_ne hj'] with i hi hne
  apply (div_eq_iff hne).mpr
  have hji : ⟪X j, Y i⟫_ℝ = - ⟪Y j, X i⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, pair_derivative hj hi]
    rfl
  simp only [inner_sub_right, real_inner_smul_right, hji, sub_sub_cancel]

end UniqueCFT.Magnetic
end
