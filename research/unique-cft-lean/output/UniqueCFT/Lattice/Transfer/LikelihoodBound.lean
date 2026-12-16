module

public import UniqueCFT.Lattice.Transfer.Signed
public import UniqueCFT.Entropy.Kosaki.Germ
import Mathlib.Tactic.Positivity

/-!
# Bounded Gaussian tests against an invisible sequence of endpoint functions

The signal dimension and the test value are fixed before taking a mesh
limit. The loss of the pointwise Gaussian bound at infinity is handled by
the normalized moving envelope of the report law.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Filter Entropy Entropy.Transfer Entropy.Kosaki
open Observation.Gaussian
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {Z : Ω → Ξ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → Ω → E} {X : Ω → E}

omit [FiniteDimensional ℝ E] in
theorem kernel_limit (hZ : MeasurePreserving Z μ ν)
    (hs : ∀ n, Measurable (S n)) (hx : Measurable[MeasurableSpace.comap Z mΞ] X)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω) atTop (𝓝 (X ω))) (y : E) :
    ∃ (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 ν),
      Tendsto u atTop (𝓝 (Lp.compMeasurePreservingₗᵢ ℝ Z hZ v)) ∧
      ∀ n, u n =ᵐ[μ] fun ω => kernel (S n ω) y := by
  let K := Real.exp (‖y‖^2 / 2)
  have hb (x : E) : |kernel x y| ≤ K :=
    (abs_of_pos (kernel_pos _ _)).trans_le (kernel_le _ _)
  have h (n : ℕ) : MemLp (fun ω => kernel (S n ω) y) 2 μ :=
    MemLp.of_bound ((continuous_shift_kernel y).measurable.comp (hs n)).aestronglyMeasurable K
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb _))
  let u n := (h n).toLp _
  have he : ∀ n, u n =ᵐ[μ] fun ω => kernel (S n ω) y := fun n => (h n).coeFn_toLp
  obtain ⟨v, _, _, hv⟩ := bounded_lpMeas_pullback hZ le_rfl (Real.exp_pos _).le
    ((continuous_shift_kernel y).measurable.comp hx) (fun _ => hb _)
  refine ⟨u, v, tendsto_L2_of_bound (K := K) ?_ ?_, he⟩
  · exact fun n => (he n).mono fun ω hω => (congrArg abs hω).trans_le (hb _)
  filter_upwards [ae_all_iff.mpr he, hv, ht] with ω he' hv' hω
  rw [hv']
  exact (((continuous_shift_kernel y).tendsto _).comp hω).congr fun n => (he' n).symm

/-- No integrable bound uniform in the signal value is assumed. -/
theorem signed_likelihood_zero
    (hs : ∀ n, Measurable (S n)) (hx : Measurable X)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => S n ω) atTop (𝓝 (X ω)))
    {F : ℕ → Ω → ℝ} (mf : ∀ n, Measurable (F n)) (hf : ∀ n ω, |F n ω| ≤ 1)
    (hp : ∀ y : E, Tendsto (fun n => ∫ ω, F n ω * kernel (S n ω) y ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, |∫ ω, F n ω * kernel (S n ω) y ∂μ| ∂stdGaussian E)
      atTop (𝓝 0) := by
  apply (likelihood_of_signals hs hx ht).abs_integral_zero
  · intro n
    have hm : Measurable (fun z : E × Ω => F n z.2 * kernel (S n z.2) z.1) := by
      unfold kernel
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  · intro n y
    have h : Integrable (fun ω => kernel (S n ω) y) μ :=
      Integrable.of_bound ((continuous_shift_kernel y).measurable.comp (hs n)).aestronglyMeasurable
        (Real.exp (‖y‖ ^ 2 / 2)) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
          exact kernel_le _ _)
    have hb (ω : Ω) : |F n ω * kernel (S n ω) y| ≤ kernel (S n ω) y := by
      rw [abs_mul, abs_of_pos (kernel_pos _ _)]
      exact mul_le_of_le_one_left (kernel_pos _ _).le (hf _ _)
    have hi : Integrable (fun ω => F n ω * kernel (S n ω) y) μ :=
      h.mono' ((mf n).mul ((continuous_shift_kernel y).measurable.comp
        (hs n))).aestronglyMeasurable (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hb ω))
    exact abs_integral_le_integral_abs.trans (integral_mono hi.abs h hb)
  exact ae_of_all _ hp

end UniqueCFT.Transfer
end
