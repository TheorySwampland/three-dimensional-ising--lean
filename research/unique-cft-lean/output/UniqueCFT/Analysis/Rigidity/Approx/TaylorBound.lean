module

public import UniqueCFT.Analysis.Rigidity.Approx.TaylorRadius
import Mathlib.Tactic.Positivity

/-! Absolute convergence of the coordinate expansion. Grouping by
total degree costs at most one factor of the number of coordinates
for each letter in a multilinear term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped ENNReal NNReal

variable {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ)

theorem level_norm_le {n : ℕ} (s : Finset (σ →₀ ℕ)) (hs : ∀ d ∈ s, d.degree = n) :
    (∑ d ∈ s, ‖coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor P))‖) ≤
      (Fintype.card σ : ℝ)^n * ‖P n‖ := by
  have h (w : Fin n → σ) : ‖P n (letter w)‖ ≤ ‖P n‖ := by
    simpa only [letter,Pi.norm_single,norm_one,prod_const_one,mul_one] using
      (P n).le_opNorm (letter w)
  refine le_trans (b := ∑ d ∈ s, ∑ w : Fin n → σ with counts w = d, ‖P n‖) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    rw [coeff_map]
    change ‖((coeff d (taylor P) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,coeff_taylor _ (hs d hd)]
    exact norm_sum_le_of_le _ (fun w _ => h w)
  rw [sum_fiberwise_eq_sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

theorem conv_of_radius (hp : 0 < P.radius) :
    Conv (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor P)) := by
  obtain ⟨s,hs,hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have ht : 0 < (s : ℝ) := by simpa using ENNReal.coe_pos.mp hs
  let r := (s:ℝ)/((Fintype.card σ:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have hm : (Fintype.card σ:ℝ)*r ≤ s :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hh := P.summable_norm_mul_pow hu
  refine ⟨r,hr,∑' n, ‖P n‖ * (s:ℝ)^n,fun t => ?_⟩
  let T := t.image Finsupp.degree
  rw [← sum_fiberwise_of_maps_to (s := t) (t := T) (g := Finsupp.degree)
    (fun _ hd => mem_image_of_mem _ hd)]
  refine (sum_le_sum ?_).trans (hh.sum_le_tsum T (fun _ _ => by positivity))
  intro n _
  let U := t.filter fun d => d.degree = n
  have he : ∀ d ∈ U, d.degree = n := fun _ h => (mem_filter.mp h).2
  calc
    _ = (∑ d ∈ U, ‖coeff d (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor P))‖) * r^n := by
      rw [sum_mul]
      exact sum_congr rfl fun d hd => by rw [he d hd]
    _ ≤ (Fintype.card σ:ℝ)^n * ‖P n‖ * r^n :=
      mul_le_mul_of_nonneg_right (level_norm_le P U he) (pow_nonneg hr.le _)
    _ = ‖P n‖ * ((Fintype.card σ:ℝ)*r)^n := by rw [mul_pow,mul_comm _ ‖P n‖,mul_assoc]
    _ ≤ ‖P n‖ * (s:ℝ)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm n) (norm_nonneg _)

theorem conv_taylor {f : (σ → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    Conv (MvPowerSeries.map (algebraMap ℝ ℂ) (taylor (series f))) := by
  obtain ⟨_,h⟩ := at_series hf
  exact conv_of_radius _ (h.r_pos.trans_le h.r_le)

end UniqueCFT.Rigidity.Approx
end
