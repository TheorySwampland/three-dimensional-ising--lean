module

public import UniqueCFT.Lattice.Report.Speed.Log
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite log partition function. Its first variation is the mean
under the tilted law. The quadratic remainder bound is global and
independent of the number of atoms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Speed

open Real
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] (s t : A → ℝ) {d : ℝ}

def partition := ∑ i, exp (s i)

theorem partition_pos : 0 < partition s :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

def gibbs : Law A where
  mass i := exp (s i) / partition s
  positive _ := div_pos (exp_pos _) (partition_pos _)
  total := by rw [← Finset.sum_div]; exact div_self (partition_pos s).ne'

theorem log_gibbs (i : A) : log ((gibbs s).mass i) = s i - log (partition s) := by
  change log (exp _ / _) = _
  rw [log_div (exp_pos _).ne' (partition_pos _).ne',log_exp]

theorem log_partition_dist (h : ∀ i, dist (s i) (t i) ≤ d) :
    dist (log (partition s)) (log (partition t)) ≤ d := by
  exact log_dist_total (fun i => exp_pos (s i)) (fun i => exp_pos (t i))
    (fun i => by simpa only [log_exp] using h i) (partition_pos _) (partition_pos _)

theorem log_gibbs_dist (h : ∀ i, dist (s i) (t i) ≤ d) (i : A) :
    dist (log ((gibbs s).mass i)) (log ((gibbs t).mass i)) ≤ 2*d := by
  rw [log_gibbs,log_gibbs,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (h i) (log_partition_dist _ _ h))

private theorem mass_step {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : log u - log v ≤ d) :
    u - v ≤ d * u := by
  have hl := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at hl
  have hh := mul_le_mul_of_nonneg_right hl hu.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hu.ne',one_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h hu.le]

theorem gibbs_mass_dist (h : ∀ i, dist (s i) (t i) ≤ d) (i : A) :
    |(gibbs s).mass i - (gibbs t).mass i| ≤ 2*d * ((gibbs s).mass i + (gibbs t).mass i) := by
  have hst := log_gibbs_dist s t h i
  have hd := dist_nonneg.trans hst
  rw [Real.dist_eq,abs_sub_le_iff] at hst
  have hs := (gibbs s).positive i
  have ht := (gibbs t).positive i
  exact abs_sub_le_iff.mpr ⟨(mass_step hs ht hst.1).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) hd),
    (mass_step ht hs hst.2).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) hd)⟩

theorem gibbs_mean_dist (h : ∀ i, dist (s i) (t i) ≤ d)
    {f : A → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    dist ((gibbs s).mean f) ((gibbs t).mean f) ≤ 4*d*M := by
  rw [Real.dist_eq,Law.mean,Law.mean,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := fun i => 2*d * ((gibbs s).mass i + (gibbs t).mass i) * M)
    fun i _ => ?_).trans_eq ?_
  · rw [← sub_mul,abs_mul]
    exact mul_le_mul (gibbs_mass_dist s t h i) (hf i) (abs_nonneg _)
      ((abs_nonneg _).trans (gibbs_mass_dist s t h i))
  · rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,Law.total,Law.total]
    ring

theorem log_partition_lower :
    (gibbs s).mean (fun i => t i - s i) ≤ log (partition t) - log (partition s) := by
  let p := gibbs s
  let q := gibbs t
  let D := log (partition t) - log (partition s)
  have hi (i : A) : p.mass i * (t i - s i) ≤ q.mass i - p.mass i + p.mass i * D := by
    have hh := log_le_sub_one_of_pos (div_pos (q.positive i) (p.positive i))
    rw [log_div (q.positive i).ne' (p.positive i).ne'] at hh
    have hm := mul_le_mul_of_nonneg_right hh (p.positive i).le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (p.positive i).ne',one_mul,log_gibbs,log_gibbs] at hm
    unfold D
    linarith only [hm]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,p.total,q.total,
    sub_self,zero_add,one_mul] at h
  exact h

theorem log_partition_quadratic (h : ∀ i, dist (s i) (t i) ≤ d) :
    |log (partition t) - log (partition s) - (gibbs s).mean (fun i => t i - s i)| ≤
      4*d^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (log_partition_lower s t))]
  have hu := log_partition_lower t s
  have hd := gibbs_mean_dist s t h (f := fun i => t i - s i)
    (fun i => (abs_sub_comm _ _).trans_le ((Real.dist_eq _ _).symm.trans_le (h i)))
  rw [Law.mean_sub] at hu
  rw [Law.mean_sub,Law.mean_sub,Real.dist_eq,abs_le] at hd
  rw [Law.mean_sub]
  linarith only [hu,hd.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem log_partition_derivative {f : A → E → ℝ} {D : A → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i, HasFDerivAt (f i) (D i) x) :
    HasFDerivAt (fun y => log (partition (fun i => f i y)))
      (∑ i, (gibbs (fun j => f j x)).mass i • D i) x := by
  have hf := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).exp)
  refine (hf.log (partition_pos (fun j => f j x)).ne').congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp only [sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,gibbs,partition]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end UniqueCFT.Report.Speed
end
