module

public import UniqueCFT.Analysis.Rigidity.Approx.Taylor
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-! Symmetrization of any convergent local expansion preserves its
radius of convergence and its diagonal terms. In particular the
canonical factorial normalization can be used in finite local rings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open Filter Set Finset
open scoped Topology ENNReal

variable {σ : Type} [Fintype σ] {f : (σ → ℝ) → ℝ}
    {P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ} {r : ℝ≥0∞}

theorem series_norm_le (hp : HasFPowerSeriesOnBall f P 0 r) (n : ℕ) :
    ‖series f n‖ ≤ ‖P n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [series,smul_apply,smul_eq_mul,hp.iteratedFDeriv_eq_sum_of_completeSpace,
    norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mpr
  have hm : ∀ e : Equiv.Perm (Fin n),
      ‖P n (fun i => x (e i))‖ ≤ ‖P n‖ * ∏ i, ‖x i‖ := by
    intro e
    exact ((P n).le_opNorm _).trans_eq (congrArg (‖P n‖ * ·)
      (Equiv.prod_comp e (fun i => ‖x i‖)))
  refine (norm_sum_le_of_le _ (fun e _ => hm e)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem series_diagonal (hp : HasFPowerSeriesOnBall f P 0 r) (n : ℕ) (x : σ → ℝ) :
    series f n (fun _ => x) = P n (fun _ => x) := by
  rw [series,smul_apply,smul_eq_mul,hp.iteratedFDeriv_eq_sum_of_completeSpace,
    sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (n.factorial:ℝ) ≠ 0)]

theorem onBall_series (hp : HasFPowerSeriesOnBall f P 0 r) :
    HasFPowerSeriesOnBall f (series f) 0 r := by
  refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le (series_norm_le hp)),
    hp.r_pos,?_⟩
  intro x hx
  simpa only [series_diagonal hp] using hp.hasSum hx

theorem at_series (hf : AnalyticAt ℝ f 0) : HasFPowerSeriesAt f (series f) 0 := by
  obtain ⟨_,r,h⟩ := hf
  exact ⟨r,onBall_series h⟩

end UniqueCFT.Rigidity.Approx
end
