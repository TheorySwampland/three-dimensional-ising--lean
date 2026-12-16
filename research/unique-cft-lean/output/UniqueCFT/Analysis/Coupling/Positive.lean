module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Recovering positive L² readings from their truncations

The mixed scalar product of two positive readings dominates the scalar
product of their truncations. Convergence of the second moments rules
out loss in the tail without any joint density assumptions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem inner_eq (u v : Lp ℝ 2 P) : ⟪u, v⟫ = ∫ x, u x * v x ∂P := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [Real.inner_apply])

theorem norm_sq_eq {u : Lp ℝ 2 P} {F : Ω → ℝ} (hu : u =ᵐ[P] F) :
    ‖u‖ ^ 2 = ∫ x, (F x) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  rw [hx, sq]

theorem tendsto_nonneg_of_caps {u : ℕ → Lp ℝ 2 P} {v : Lp ℝ 2 P}
    (hu : ∀ n, ∀ᵐ x ∂P, 0 ≤ u n x) (hv : ∀ᵐ x ∂P, 0 ≤ v x)
    (hs : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)))
    (hc : ∀ k : ℕ, ∃ (g : ℕ → Lp ℝ 2 P) (h : Lp ℝ 2 P),
      (∀ n, g n =ᵐ[P] fun x => min (k : ℝ) (u n x)) ∧
      (h =ᵐ[P] fun x => min (k : ℝ) (v x)) ∧ Tendsto g atTop (𝓝 h)) :
    Tendsto u atTop (𝓝 v) := by
  choose g h hg hh ht using hc
  have hm (k n : ℕ) : ⟪g k n, h k⟫ ≤ ⟪u n, v⟫ := by
    rw [inner_eq, inner_eq]
    apply integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
      ((Lp.memLp _).integrable_mul (Lp.memLp _))
    filter_upwards [hg k n, hh k, hu n, hv] with x hx hy hp hq
    rw [hx, hy]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (Nat.cast_nonneg _) hq) hp
  have hz : Tendsto (fun k => ‖h k‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    rw [norm_sq_eq (u := v) (F := ⇑v) EventuallyEq.rfl]
    simp_rw [fun k => norm_sq_eq (hh k)]
    refine tendsto_integral_of_dominated_convergence (fun x => (v x)^2) ?_
      (Lp.memLp v).integrable_sq ?_ ?_
    · exact fun k => (show Continuous (fun x : ℝ => (min (k : ℝ) x)^2) by
        fun_prop).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
    · intro k
      filter_upwards [hv] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg _) hx) (min_le_right _ _) _
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' <| by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (v x))]
          with k hk
        rw [min_eq_right hk]
  have hd : Tendsto (fun n => dist (u n) v ^ 2) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ => he.trans_le
      (sq_nonneg _), ?_⟩
    intro ε hε
    obtain ⟨k, hk⟩ := (hz.eventually_const_lt
      (show ‖v‖ ^ 2 - ε / 2 < ‖v‖ ^ 2 by linarith)).exists
    have hm' := hs.sub (((ht k).inner tendsto_const_nhds).const_mul (2 : ℝ) :
      Tendsto (fun n => 2 * ⟪g k n, h k⟫) atTop (𝓝 (2 * ⟪h k, h k⟫)))
    have hzero : ‖v‖ ^ 2 - 2 * ⟪h k, h k⟫ < ε - ‖v‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      linarith
    filter_upwards [hm'.eventually_lt_const hzero] with n hn
    rw [dist_eq_norm, norm_sub_sq_real]
    linarith only [hn, hm k n]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hd.sqrt

end UniqueCFT.Coupling

end
