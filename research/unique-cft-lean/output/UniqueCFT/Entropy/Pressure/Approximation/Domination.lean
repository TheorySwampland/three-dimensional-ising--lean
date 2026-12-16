module

public import UniqueCFT.Entropy.Pressure.Approximation.Bounds
public import UniqueCFT.Entropy.Pressure.Relative
import Mathlib.Tactic.Linarith

/-! A uniform vector-state domination bound gives an integrable
resolvent envelope, including for singular states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Set Filter MeasureTheory PulseWord.Algebra
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ξ : H} {K t : ℝ}

def Dominated (M : VonNeumannAlgebra H) (Ω ξ : H) (K : ℝ) : Prop :=
  ∀ X ∈ M, ‖X ξ‖ ≤ K * ‖X Ω‖

theorem Dominated.mono (h : Dominated M Ω ξ K) (hn : N ≤ M) : Dominated N Ω ξ K :=
  fun X hX => h X (hn hX)

theorem Dominated.bound (h : Dominated M Ω ξ K) (hx : ‖ξ‖ = 1) (ht : 0 < t) :
    value M Ω ξ t ≤ K^2 := by
  rw [value_eq]
  apply ciSup_le
  intro X
  have h₁ : (⟪ξ,X.val ξ⟫_ℂ).re ≤ K * ‖star X.val Ω‖ := by
    have he : ⟪ξ,X.val ξ⟫_ℂ = ⟪star X.val ξ,ξ⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [he]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx, mul_one]
    exact h (star X.val) (star_mem X.property)
  rw [direct, sample]
  linarith only [h₁, sq_nonneg (K-‖star X.val Ω‖), mul_nonneg ht.le (sq_nonneg ‖X.val ξ‖)]

theorem Dominated.envelope (h : Dominated M Ω ξ K) (hu : ‖Ω‖ = 1)
    (hx : ‖ξ‖ = 1) (ht : 0 < t) :
    ‖Kosaki.integrand (value M Ω ξ) t‖ ≤ Kosaki.envelope (K^2) t := by
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg M hu hx ht)]
  exact Kosaki.integrand_le_envelope ht (h.bound hx ht) (value_upper M Ω hx ht)

theorem Dominated.finite (h : Dominated M Ω ξ K) (hu : ‖Ω‖ = 1)
    (hx : ‖ξ‖ = 1) : FiniteD M Ω ξ := by
  refine (Kosaki.integrableOn_envelope (K^2)).mono_nonneg
    ((integrand_continuousOn M Ω ξ).aestronglyMeasurable measurableSet_Ioi) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrand_nonneg M hu hx ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Kosaki.integrand_le_envelope ht (h.bound hx ht) (value_upper M Ω hx ht)

theorem dominated_tendsto {f : ℕ → H} (hu : ‖Ω‖ = 1) (hv : ∀ n, ‖f n‖ = 1)
    (hd : ∀ n, Dominated M Ω (f n) K) (hf : Tendsto f atTop (𝓝 ξ)) :
    Tendsto (fun n => D M Ω (f n)) atTop (𝓝 (D M Ω ξ)) := by
  refine tendsto_integral_of_dominated_convergence (Kosaki.envelope (K^2))
    (fun n => (integrand_continuousOn M Ω (f n)).aestronglyMeasurable measurableSet_Ioi)
    (Kosaki.integrableOn_envelope _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hd n).envelope hu (hv n) ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (value_tendsto M Ω hf tendsto_const_nhds ht).sub_const _

end UniqueCFT.Entropy.Pressure.Approximation
end
