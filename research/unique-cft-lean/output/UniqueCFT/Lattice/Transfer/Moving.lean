module

public import UniqueCFT.Lattice.Transfer.Screen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Passing a varying bounded replacement through fixed signal coordinates

The finite spin alphabets, the posterior kernels, and the endpoint tests
may all vary. No compactness of the sequence of bounded test functions
is assumed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy.Transfer
open scoped Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

abbrev Rule (P : ι → Type*) (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] :=
  ∀ i, Averaging (P i) (E i) shiftDistance

variable {P : ι → Type*}

theorem continuous_replacement (R : Rule P E) {F : Label P → ℝ} (hf : ∀ x, |F x| ≤ 1)
    (l : List ι) (a : Label P) :
    Continuous (fun x => Averaging.replace R F l x a) := by
  apply continuous_iff_seqContinuous.mpr
  intro y x hy
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply, Real.dist_eq]
  exact Averaging.moving_test (fun _ => R) (fun _ => F) (fun _ => hf) l y (fun _ => x)
    (fun _ => a) (fun i => shiftDistance_tendsto (tendsto_pi_nhds.mp hy i))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : ℕ → ι → Type*}

/-- A changing observable of all smoothed labels may be evaluated on
the limiting signals before the remote test is applied. -/
theorem moving_replacement (R : ∀ n, Rule (B n) E)
    (F : ∀ n, Label (B n) → ℝ) (hf : ∀ n x, |F n x| ≤ 1)
    (l : List ι) (a : ∀ n, Label (B n))
    {x : ℕ → Ω → Label E} {y : Ω → Label E}
    (mx : ∀ n, Measurable (x n)) (my : Measurable y)
    (hx : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => x n ω i) atTop (𝓝 (y ω i)))
    {G : ℕ → Ω → ℝ} (mg : ∀ n, Measurable (G n)) (hg : ∀ n ω, |G n ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, G n ω *
      (Averaging.replace (R n) (F n) l (x n ω) (a n) -
        Averaging.replace (R n) (F n) l (y ω) (a n)) ∂μ) atTop (𝓝 0) := by
  let W n z := Averaging.replace (R n) (F n) l z (a n)
  have hm (n : ℕ) : Measurable (W n) := (continuous_replacement (R n) (hf n) l (a n)).measurable
  have hu (n : ℕ) (z : Label E) : |W n z| ≤ 1 := Averaging.replace_bound (R n) (hf n) l _ _
  have hb (n : ℕ) (ω : Ω) : |G n ω * (W n (x n ω) - W n (y ω))| ≤
      |W n (x n ω) - W n (y ω)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg n ω)
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => G n ω * (W n (x n ω) - W n (y ω))) (f := fun _ => (0 : ℝ))
    (fun _ => (2 : ℝ))
    (fun n => ((mg n).mul (((hm n).comp (mx n)).sub
      ((hm n).comp my))).aestronglyMeasurable) (integrable_const _)
  simp only [integral_zero] at hd
  apply hd
  · intro n
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    exact (hb n ω).trans ((abs_sub _ _).trans
      ((add_le_add (hu _ _) (hu _ _)).trans_eq (by norm_num)))
  · filter_upwards [hx] with ω hω
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact hb n ω)
      (Averaging.moving_test R F hf l (fun n => x n ω) (fun _ => y ω) a
        (fun i => shiftDistance_tendsto (hω i)))

end UniqueCFT.Transfer
end
