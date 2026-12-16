module

public import UniqueCFT.Lattice.Report.Speed.Partition
public import UniqueCFT.Lattice.Report.Polymer.LogPlane
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalize a finite complex partition by its value on the real
base field. When all individual log weights move by at most one
quarter the ratio remains in the right half-plane. The logarithm
is bounded independently of the number of fine assignments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Speed

open Filter Set Metric
open scoped Topology Classical

variable {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℂ E]

def tilt (p : I → ℝ) (u : I → ℂ) :=
  ∑ i, ((gibbs p).mass i : ℂ) * Complex.exp (u i - p i)

theorem tilt_bound (p : I → ℝ) (u : I → ℂ) (h : ∀ i, ‖u i-p i‖ ≤ 1/4) :
    ‖tilt p u - 1‖ ≤ 1/2 := by
  let M := gibbs p
  have ht : (∑ i, (M.mass i : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,M.total,Complex.ofReal_one]
  have he : tilt p u - 1 =
      ∑ i, (M.mass i : ℂ) * (Complex.exp (u i-p i)-1) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,ht]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun i => M.mass i * (1/2)) fun i _ => ?_) ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (M.positive i)]
    apply mul_le_mul_of_nonneg_left _ (M.positive i).le
    exact (Complex.norm_exp_sub_one_le ((h i).trans (by norm_num))).trans
      ((mul_le_mul_of_nonneg_left (h i) zero_le_two).trans_eq (by norm_num))
  rw [← Finset.sum_mul,M.total,one_mul]

theorem tilt_real (p q : I → ℝ) :
    tilt p (fun i => (q i:ℂ)) = ((partition q / partition p : ℝ) : ℂ) := by
  unfold tilt
  rw [show partition q = ∑ i, Real.exp (q i) from rfl,Finset.sum_div,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_sub,← Complex.ofReal_exp,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change Real.exp (p i) / partition p * Real.exp (q i - p i) = _
  rw [Real.exp_sub]
  field_simp

def logCap := |Real.log (1/2)| + |Real.log 2| + Real.pi

theorem log_tilt_bound (p : I → ℝ) (u : I → ℂ) (h : ∀ i, ‖u i-p i‖ ≤ 1/4) :
    1/2 ≤ (tilt p u).re ∧ ‖Complex.log (tilt p u)‖ ≤ logCap := by
  have hh := tilt_bound p u h
  have hl : 1/2 ≤ (tilt p u).re := by
    have ht := (Complex.re_le_norm (1-tilt p u)).trans ((norm_sub_rev _ _).le.trans hh)
    rw [Complex.sub_re,Complex.one_re] at ht
    linarith only [ht]
  have hu := (norm_le_norm_sub_add (tilt p u) 1).trans (add_le_add_left hh _)
  rw [norm_one] at hu
  exact ⟨hl,Polymer.log_cost (by norm_num) hl (hu.trans (by norm_num : (1:ℝ)/2+1 ≤ 2))⟩

theorem log_tilt_real (p q : I → ℝ) :
    (Complex.log (tilt p (fun i => (q i:ℂ)))).re =
      Real.log (partition q) - Real.log (partition p) := by
  rw [tilt_real,← Complex.ofReal_log (div_nonneg (partition_pos q).le (partition_pos p).le),
    Complex.ofReal_re,Real.log_div (partition_pos q).ne' (partition_pos p).ne']

theorem log_tilt_analytic {V : Set E} (p : I → ℝ) (F : I → E → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℂ (F i) V) (hb : ∀ z ∈ V, ∀ i, ‖F i z - p i‖ ≤ 1/4) :
    AnalyticOnNhd ℂ (fun z => Complex.log (tilt p fun i => F i z)) V := by
  intro z hz
  have ht : AnalyticAt ℂ (fun y => tilt p fun i => F i y) z :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul ((ha i z hz).sub analyticAt_const).cexp'
  exact ht.clog (Complex.mem_slitPlane_iff.mpr (.inl
    (lt_of_lt_of_le (by norm_num) (log_tilt_bound p _ (hb z hz)).1)))

end UniqueCFT.Report.Speed
end
