module

public import UniqueCFT.Analysis.Semigroup.Slope
public import UniqueCFT.Analysis.Semigroup.Increment
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Splitting time in half factors the mixed second increment into
two first increments in operator norm. This gives the derivative
without choosing eigenvectors or using a spectral gap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SymmetricSemigroup.Laws

open Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ → H →L[ℝ] H} (d : Laws T) {s t a : ℝ}

include d

private theorem norm_increasing (ha : 0 < a) (hs : a ≤ s) (ht : s < t) :
    ‖T s - T t‖ ≤ a⁻¹ * |s-t| := by
  have hh := d.norm_step (ha.trans_le hs) (sub_pos.mpr ht)
  rw [show s + (t-s) = t by ring] at hh
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht),← div_eq_inv_mul]
  exact hh.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) ha hs)

theorem norm_sub (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) :
    ‖T s - T t‖ ≤ a⁻¹ * |s-t| := by
  rcases lt_trichotomy s t with h|h|h
  · exact d.norm_increasing ha hs h
  · simp [h]
  · rw [norm_sub_rev,abs_sub_comm]
    exact d.norm_increasing ha ht h

theorem continuousOn_from (ha : 0 < a) : ContinuousOn T (Ici a) := by
  have hl : LipschitzOnWith (⟨a⁻¹,by positivity⟩ : NNReal) T (Ici a) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [dist_eq_norm,Real.dist_eq]
    exact d.norm_sub ha hx hy
  exact hl.continuousOn

theorem continuousAt (ht : 0 < t) : ContinuousAt T t :=
  (d.continuousOn_from (half_pos ht)).continuousAt (Ici_mem_nhds (half_lt_self ht))

theorem mixed (ht : 0 < t) {x y : ℝ} (hx : |x| < t/4) (hy : |y| < t/4) :
    ‖T (t+(x+y)) - T (t+x) - (T (t+y)-T t)‖ ≤ ((t/4)⁻¹^2*|x|)*|y| := by
  have ha : 0 < t/4 := by positivity
  have h₀ : t/4 ≤ t/2 := by linarith only [ht]
  have hb : t/4 ≤ t/2+x := by linarith only [(abs_lt.mp hx).1]
  have hc : t/4 ≤ t/2+y := by linarith only [(abs_lt.mp hy).1]
  have hp := ha.le.trans h₀
  have h₁ := ha.le.trans hb
  have h₂ := ha.le.trans hc
  have he : T (t+(x+y)) - T (t+x) - (T (t+y)-T t) =
      (T (t/2+x)-T (t/2))*(T (t/2+y)-T (t/2)) := by
    rw [sub_mul,mul_sub,mul_sub,← d.add h₁ h₂,← d.add h₁ hp,← d.add hp h₂,← d.add hp hp,
      add_halves,show t/2+x+(t/2+y) = t+(x+y) by ring,
      show t/2+x+t/2 = t+x by ring,show t/2+(t/2+y) = t+y by ring]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_mul (d.norm_sub ha hb h₀) (d.norm_sub ha hc h₀)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [add_sub_cancel_left,add_sub_cancel_left]
  ring

variable [CompleteSpace H]

theorem differentiableAt (ht : 0 < t) : DifferentiableAt ℝ T t := by
  let g := fun x : ℝ => T (max (t/2) (t+x))
  have hg : Continuous g := (d.continuousOn_from (half_pos ht)).comp_continuous
    (show Continuous (fun x => max (t/2) (t+x)) by fun_prop) (fun _ => le_max_left _ _)
  have he (x : ℝ) (hx : -(t/2) ≤ x) : g x = T (t+x) := by
    unfold g
    rw [max_eq_right (by linarith only [hx] : t/2 ≤ t+x)]
  have hd : DifferentiableAt ℝ g 0 := by
    apply differentiableAt_of_mixed hg (by positivity : 0 < t/4) (sq_nonneg (t/4)⁻¹)
    intro x y hx hy
    have hx' := (abs_lt.mp hx).1
    have hy' := (abs_lt.mp hy).1
    rw [he _ (by linarith only [hx',hy']),he _ (by linarith only [hx',ht]),
      he _ (by linarith only [hy',ht]),he 0 (by linarith only [ht]),add_zero]
    exact d.mixed ht hx hy
  have hd' : DifferentiableAt ℝ (fun x => T (t+x)) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds (neg_lt_zero.mpr (half_pos ht))] with x hx
    exact (he _ hx).symm
  have hT : HasDerivAt T (deriv (fun x => T (t+x)) 0) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [zero_add,add_zero] using hd'.hasDerivAt.tendsto_slope_zero
  exact hT.differentiableAt

end UniqueCFT.SymmetricSemigroup.Laws
end
