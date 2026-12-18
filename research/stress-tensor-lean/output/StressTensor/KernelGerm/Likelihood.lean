module

public import StressTensor.KernelGerm.Basic
import UniqueCFT.Observation.CellCovariance

/-! A weak residual may have small, nonzero pairings with observations
on a slightly enlarged region. Controlling the positive excess of its
signed likelihood avoids any pointwise Gaussian tail hypothesis. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open MeasureTheory ProbabilityTheory Filter
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Observation.Gaussian
open scoped Topology RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def envelope (P : Measure Ω) (X : Ω → E) (v : Lp ℝ 2 P) (y : E) : ℝ :=
  ∫ ω, |v ω| * kernel (X ω) y ∂P

theorem envelope_bound {X : Ω → E} (hx : Measurable X) (v : Lp ℝ 2 P) :
    Integrable (envelope P X v) (stdGaussian E) ∧
      (∫ y, envelope P X v y ∂stdGaussian E) ≤ ‖v‖ := by
  have hm : Measurable (fun w : Ω × E => |v w.1| * kernel (X w.1) w.2) := by
    have hv := (Lp.stronglyMeasurable v).measurable
    unfold kernel
    fun_prop
  have hi : Integrable (fun w : Ω × E => |v w.1| * kernel (X w.1) w.2)
      (P.prod (stdGaussian E)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => (integrable_kernel (X ω)).const_mul |v ω|, ?_⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (kernel_pos _ _),
      integral_const_mul, integral_kernel, mul_one]
    exact ((Lp.memLp v).integrable (by norm_num)).abs
  refine ⟨hi.integral_prod_right, ?_⟩
  unfold envelope
  rw [← integral_integral_swap (f := fun ω y => |v ω| * kernel (X ω) y) hi]
  simp only [integral_const_mul, integral_kernel, mul_one]
  apply Observation.integral_abs_le_of_sq (Lp.memLp v) (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq, le_refl]

variable {S : ℕ → Ω → E} {X : Ω → E} {F : ℕ → Ω → ℝ}

theorem likelihood_bound
    (hs : ∀ n, Measurable (S n)) (hx : Measurable X)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω)))
    (mf : ∀ n, Measurable (F n)) (hf : ∀ n ω, |F n ω| ≤ 1)
    (v : Lp ℝ 2 P)
    (hp : ∀ y : E, ∃ c : ℝ, |c| ≤ envelope P X v y ∧
      Tendsto (fun n => ∫ ω, F n ω * kernel (S n ω) y ∂P) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∫ y, |∫ ω, F n ω * kernel (S n ω) y ∂P| ∂stdGaussian E) ≤ ‖v‖ + ε := by
  let L (n : ℕ) (y : E) := ∫ ω, F n ω * kernel (S n ω) y ∂P
  let D := envelope P X v
  let g (n : ℕ) (y : E) := max (|L n y| - D y) 0
  have hd (y : E) : 0 ≤ D y :=
    integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (kernel_pos _ _).le
  obtain ⟨hi, hb⟩ := envelope_bound hx v
  have hL (n : ℕ) : AEStronglyMeasurable (L n) (stdGaussian E) := by
    have hm : Measurable (fun z : E × Ω => F n z.2 * kernel (S n z.2) z.1) := by
      unfold kernel
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hL' (n : ℕ) (y : E) : |L n y| ≤ noisyDensity P (S n) y := by
    have h : Integrable (fun ω => kernel (S n ω) y) P :=
      Integrable.of_bound ((continuous_shift_kernel y).measurable.comp (hs n)).aestronglyMeasurable
        (Real.exp (‖y‖ ^ 2 / 2)) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _)]
          exact kernel_le _ _)
    have h' (ω : Ω) : |F n ω * kernel (S n ω) y| ≤ kernel (S n ω) y := by
      rw [abs_mul, abs_of_pos (kernel_pos _ _)]
      exact mul_le_of_le_one_left (kernel_pos _ _).le (hf _ _)
    have hi' : Integrable (fun ω => F n ω * kernel (S n ω) y) P :=
      h.mono' ((mf n).mul ((continuous_shift_kernel y).measurable.comp
        (hs n))).aestronglyMeasurable (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (h' ω))
    exact abs_integral_le_integral_abs.trans (integral_mono hi'.abs h h')
  have hg (n : ℕ) : AEStronglyMeasurable (g n) (stdGaussian E) :=
    ((hL n).norm.sub hi.aestronglyMeasurable).sup aestronglyMeasurable_const
  have hgn (n : ℕ) (y : E) : |g n y| ≤ noisyDensity P (S n) y := by
    rw [abs_of_nonneg (le_max_right _ (0 : ℝ))]
    exact (max_le (sub_le_self _ (hd y)) (abs_nonneg _)).trans (hL' n y)
  have hr := likelihood_of_signals hs hx ht
  have ht' : Tendsto (fun n => ∫ y, |g n y| ∂stdGaussian E) atTop (𝓝 0) := by
    apply hr.abs_integral_zero hg hgn
    refine ae_of_all _ fun y => ?_
    obtain ⟨c, hc, ht⟩ := hp y
    have ht' := (ht.abs.sub_const (D y)).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_right (sub_nonpos.mpr hc)] at ht'
    exact ht'
  filter_upwards [ht'.eventually_le_const hε] with n hn
  have hiL := (hr.integrable n).mono' (hL n)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hL' n y))
  have hig := (hr.integrable n).mono' (hg n)
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hgn n y))
  have hdom (y : E) : |L n y| ≤ D y + |g n y| :=
    sub_le_iff_le_add'.mp ((le_max_left _ _).trans (le_abs_self _))
  have h := integral_mono hiL.abs (hi.add hig.abs) hdom
  simp only [Pi.add_apply, integral_add hi hig.abs] at h
  exact h.trans (add_le_add hb hn)

end StressTensor.KernelGerm
end
