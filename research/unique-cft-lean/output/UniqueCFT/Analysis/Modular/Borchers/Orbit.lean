module

public import UniqueCFT.Analysis.Modular.Borchers.Graph
public import UniqueCFT.Analysis.Modular.Borchers.Strip
public import UniqueCFT.Analysis.Modular.Gaussian.Orbit
public import UniqueCFT.Analysis.Modular.Analytic.Reflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A dense family of bounded analytic vectors for modular time

The upper edge of the strip is the modular conjugate on real vectors.
The stronger graph formulation is valid for every vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Borchers

open scoped Real

variable (S : StandardSubspace E)

/-- Modular evolution at complex time of a Gaussian-smoothed vector. -/
def orbit (z : ℂ) (x : E) := lift S (waveMap (-z * I / (2 * π))) x

theorem orbit_differentiable (x : E) : Differentiable ℂ (fun z => orbit S z x) := by
  let W := (ContinuousLinearMap.apply ℂ E x).comp (liftLinear S)
  exact (W.differentiable.comp differentiable_waveMap).comp
    (show Differentiable ℂ (fun z : ℂ => -z * I / (2 * π)) by fun_prop)

theorem orbit_add (t : ℝ) (z : ℂ) (x : E) :
    orbit S (z + t) x = motion S t (orbit S z x) := by
  rw [orbit, orbit, motion_wave_shift]
  congr 3
  ring

theorem orbit_base (t : ℝ) (x : E) : orbit S t x = motion S t (zeroOperator S x) := by
  have h : lift S (waveMap 0) = zeroOperator S :=
    lift_real S continuous_zeroWave.continuousOn (fun s => (zeroWave_eq s.val).symm)
  rw [← h, motion_wave]
  rfl

theorem orbit_top (t : ℝ) (x : E) :
    orbit S (t + π * I) x = motion S t (lift S (waveMap (1/2)) x) := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [add_comm, orbit_add, orbit, show -(π * I) * I / (2 * π) = 1/2 by
    rw [neg_mul, mul_assoc, I_mul_I]; field_simp]

theorem orbit_bound (x : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip, ‖orbit S z x‖ ≤ C := by
  have hc : Continuous (fun t : ℝ => orbit S (t * I) x) :=
    (orbit_differentiable S x).continuous.comp (continuous_ofReal.mul continuous_const)
  obtain ⟨C, hb⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hb 0 ⟨le_rfl,Real.pi_pos.le⟩), fun z hz => ?_⟩
  have he := orbit_add S z.re (z.im * I) x
  rw [add_comm, re_add_im] at he
  rw [he, (motion S _).norm_map]
  exact hb z.im hz

theorem orbit_graph (t : ℝ) (x : E) :
    Graph S (orbit S t x) (polar S (orbit S (t + π * I) x)) := by
  rw [orbit_base, orbit_top, polar_motion]
  apply Graph.motion
  apply graph_of_flip
  rw [flip_polar, ← mul_apply_eq_comp, modulus_mul_half, mul_apply_eq_comp,
    sub_apply, one_apply_eq_self]

theorem orbit_mem (t : ℝ) {x : E} (hx : x ∈ S.toClosedSubmodule) :
    orbit S t x ∈ S.toClosedSubmodule := by
  rw [orbit_base]
  exact motion_mem (zeroOperator_mem S hx) t

theorem orbit_top_real (t : ℝ) {x : E} (hx : x ∈ S.toClosedSubmodule) :
    orbit S (t + π * I) x = polar S (orbit S t x) := by
  rw [orbit_top, orbit_base, polar_motion, polar_zeroOperator hx]

theorem zeroOperator_dense : DenseRange (zeroOperator S) := by
  change Dense (LinearMap.range (zeroOperator S).toLinearMap : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint,
    (zeroOperator_selfAdjoint S).star_eq, LinearMap.ker_eq_bot.mpr (zeroOperator_injective S)]
  exact Submodule.bot_orthogonal_eq_top

end Borchers

end UniqueCFT.Modular
end
