module

public import UniqueCFT.Lattice.Report.Restart.Estimate
import Mathlib.Tactic.Ring

/-! Exact second moment at a single block. The diagonal term is the
conditional variance of the private signs and the remaining term is
the square of the signed signal on the original spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

private theorem diagonal (p : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (i : I) :
    (Law.array p).mean (fun x => noise p w H i x * noise p w H i x) =
      (w i)^2 * (1-((p i).mean H)^2) := by
  have he (x : I → A) :
      noise p w H i x * noise p w H i x =
        (w i)^2 * (1 - 2*(p i).mean H * H (x i) + ((p i).mean H)^2) := by
    rw [← sq,noise,mul_pow,sub_sq,← sq_abs (H (x i)),hH]
    ring
  simp_rw [he]
  rw [Law.mean_const_mul,Law.mean_add,Law.mean_sub,Law.mean_const_mul,coordinate_mean,
    Law.mean_const,Law.mean_const]
  ring

theorem private_variance (p : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) :
    (Law.array p).mean (fun x => (∑ i, noise p w H i x)^2) =
      ∑ i, (w i)^2 * (1-((p i).mean H)^2) := by
  simp only [sq,Finset.sum_mul_sum,Law.mean_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [sq] using diagonal p H hH w i
  exact fun j _ hj => noise_pair p w H i j hj.symm

theorem total_variance (p : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (w : I → ℝ) (t : ℝ) :
    (Law.array p).mean (fun x => (t * ∑ i, w i * H (x i))^2) =
      (t * bias p H w)^2 + ∑ i, t^2 * (w i)^2 * (1-((p i).mean H)^2) := by
  let c := t * bias p H w
  have he (x : I → A) : (t * ∑ i, w i * H (x i))^2 =
      c^2 + 2*t*c * (∑ i, noise p w H i x) + t^2 * (∑ i, noise p w H i x)^2 := by
    have hu : ∑ i, noise p w H i x = (∑ i, w i * H (x i)) - bias p H w := by
      simp only [noise,mul_sub,Finset.sum_sub_distrib,bias]
    rw [hu]
    unfold c
    ring
  simp_rw [he]
  rw [Law.mean_add,Law.mean_add,Law.mean_const,Law.mean_const_mul,Law.mean_const_mul,
    (Law.array p).mean_sum Finset.univ (noise p w H),private_variance p H hH w]
  simp only [noise_mean,Finset.sum_const_zero,mul_zero,add_zero,Finset.mul_sum,mul_assoc]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}

def variance (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :=
  ∑ i : Index n, (factor W n)^2 * (weights n f i)^2 *
    (1-((laws W n σ i).mean P.menu.mark)^2)

def power (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :=
  ((entries W.copies n).kernel σ).mean (fun x => (W.referenceGain n * U n f P.menu.mark x)^2)

theorem power_local (W : Allowed P s) (n : ℕ) (f : RealTest) :
    SpinLocal (entries W.copies n).sites (power W n f) :=
  (entries W.copies n).mean_local _

theorem variance_nonneg (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :
    0 ≤ variance W n f σ := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (by positivity)
  have h := pow_le_pow_left₀ (abs_nonneg _) ((laws W n σ i).abs_mean_bound W.reportAt.score) 2
  rw [sq_abs,one_pow] at h
  exact sub_nonneg.mpr h

theorem power_eq (W : Allowed P s) (n : ℕ) (f : RealTest) (σ : SpinConfiguration) :
    power W n f σ = (signal W n f σ)^2 + variance W n f σ := by
  rw [signal,variance,← total_variance _ _ P.menu.unit]
  apply congrArg (Law.array (laws W n σ)).mean
  funext x
  simp only [factor,U,weights,div_eq_mul_inv,mul_assoc]

theorem power_second (W : Allowed P s) (n : ℕ) :
    (∫ σ, power W n p.test σ ∂ν.val.toMeasure) = W.referenceGain n ^ 2 * W.second n := by
  simp only [power,mul_pow,Law.mean_const_mul,integral_const_mul,Allowed.second,Instrument.law_mean]

theorem power_signal (W : Allowed P s) (n : ℕ) :
    (∫ σ, (signal W n p.test σ)^2 ∂ν.val.toMeasure) ≤ W.referenceGain n ^ 2 * W.second n := by
  rw [← power_second]
  refine integral_mono ((signal_local W n p.test).square.integrable _)
    ((power_local W n p.test).integrable _) ?_
  intro σ
  exact (le_add_of_nonneg_right (variance_nonneg W n p.test σ)).trans_eq
    (power_eq W n p.test σ).symm

end UniqueCFT.Report.Restart
end
