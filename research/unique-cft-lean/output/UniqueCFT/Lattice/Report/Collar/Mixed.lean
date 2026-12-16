module

public import UniqueCFT.Lattice.Report.Collar.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A density difference paired with a moving feature tends to zero.
The test can be chosen separately at every scale. Both the joint and
independent evaluations use the original magnetic signals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open Entropy.Transfer (Draw density integral_test row_pair col_pair)
open Filter
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : CriticalState} {Z : Copies μ ν} {S T : ℕ → Finset Site}
    {E F : Type*} {s : ℕ → SpinConfiguration → E} {t : ℕ → SpinConfiguration → F}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
variable {a b : ℕ → ℕ} {g : ℕ → E → F → ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hg : ∀ᶠ n in atTop, Regular (g n))

include ha hb hg

private lemma joint_difference (h : Tracks Z S T s t) :
    Tendsto (fun n => ⟪remoteVector Z S T (a n), testVector Z S T s t (a n) (g n)⟫ -
      ⟪remoteVector Z S T (b n), testVector Z S T s t (b n) (g n)⟫) atTop (𝓝 0) := by
  let J := evaluate Z S T s t Prod.fst
  have hm (i : ℕ) (q : E → F → ℝ) : AEStronglyMeasurable (J i q) μ :=
    (joint_measurable Z S T s t i q).aestronglyMeasurable
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun n ω => J (a n) (g n) ω - J (b n) (g n) ω) (f := fun _ => (0 : ℝ))
    (fun _ => (2 : ℝ)) (Eventually.of_forall fun _ => (hm _ _).sub (hm _ _))
    (by
      filter_upwards [hg] with n hn
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add (hn.bound _ _) (hn.bound _ _)).trans_eq
        (by norm_num)))
    (integrable_const _) (h.evaluate_difference ha hb hg Prod.fst h.joint)
  rw [integral_zero] at hd
  refine hd.congr' ?_
  filter_upwards [hg] with n hn
  have hi (i : ℕ) : Integrable (J i (g n)) μ :=
    Integrable.of_bound (hm _ _) 1 (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]
      exact hn.bound _ _)
  rw [integral_sub (hi _) (hi _), inner_testVector, inner_testVector]

variable {C : ℝ} (hc : 0 ≤ C)
    (hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C)
include hc hcr

private lemma independent_difference (h : Tracks Z S T s t) :
    Tendsto (fun n => ⟪remoteVector Z S T (b n),
      testVector Z S T s t (a n) (g n) - testVector Z S T s t (b n) (g n)⟫) atTop (𝓝 0) := by
  let P := evaluate Z S T s t Prod.snd
  let W := remoteVector Z S T
  have hm (i : ℕ) (q : E → F → ℝ) : AEStronglyMeasurable (P i q) μ :=
    (Lp.memLp (testVector Z S T s t i q)).aestronglyMeasurable.congr (testVector_ae Z S T s t i q)
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun n ω => (P (a n) (g n) ω - P (b n) (g n) ω) * W (b n) ω)
    (f := fun _ => (0 : ℝ)) (fun _ => 2 * C)
    (Eventually.of_forall fun _ =>
      ((hm _ _).sub (hm _ _)).mul (Lp.memLp (W _)).aestronglyMeasurable)
    (by
      filter_upwards [hg, hb.eventually hcr] with n hn hu
      filter_upwards [(Z.draw ν S T (b n)).density_bounds (Entropy.Transfer.pair_nonneg ν.val)
        (Entropy.Transfer.sum_pair ν.val _ _) hc hu] with ω hw
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans ((add_le_add (hn.bound _ _) (hn.bound _ _)).trans_eq
        (by norm_num))) hw.2 (abs_nonneg _) (by norm_num))
    (integrable_const _)
    (by
      filter_upwards [h.evaluate_difference ha hb hg Prod.snd h.independent,
        remote_bound hc hcr Z] with ω hw hv
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero, Real.norm_eq_abs, abs_mul]
      have hz := hw.abs.mul_const C
      simp only [abs_zero, zero_mul] at hz
      exact squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((hb.eventually hv).mono fun n hn => mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hz)
  rw [integral_zero] at hd
  refine hd.congr fun n => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (testVector Z S T s t (a n) (g n))
    (testVector Z S T s t (b n) (g n)), testVector_ae Z S T s t (a n) (g n),
    testVector_ae Z S T s t (b n) (g n)] with ω hω h₁ h₂
  simp only [hω, Pi.sub_apply, h₁, h₂, Real.inner_apply, P, W, mul_comm]

theorem Tracks.mixed (h : Tracks Z S T s t) :
    Tendsto (fun n => ⟪remoteVector Z S T (a n) - remoteVector Z S T (b n),
      testVector Z S T s t (a n) (g n)⟫) atTop (𝓝 0) := by
  have ht := (joint_difference ha hb hg h).sub (independent_difference ha hb hg hc hcr h)
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [inner_sub_left, inner_sub_right]
  ring

end UniqueCFT.Report.Collar
end
