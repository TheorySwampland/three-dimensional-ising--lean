module

public import UniqueCFT.Analysis.Rigidity.Approx.Evaluation
public import UniqueCFT.Analysis.Rigidity.Approx.RealizeTerm

/-! The formal multilinear expansion of a convergent series. The
coefficient bound controls each homogeneous layer in operator norm,
including its terms of degree zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Finset
open scoped Topology NNReal ENNReal

variable {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} {r C : ℝ}

def layers (f : MvPowerSeries σ ℂ) : FormalMultilinearSeries ℝ (σ → ℝ) ℂ :=
  fun n => ∑ d ∈ level σ n, if h : d.degree = n then coeff d f • unitTerm d h else 0

theorem layers_diag (f : MvPowerSeries σ ℂ) (n : ℕ) (x : σ → ℝ) :
    layers f n (fun _ => x) = ∑ d ∈ level σ n, coeff d f * ∏ i, (x i : ℂ)^d i := by
  let e : ContinuousMultilinearMap ℝ (fun _ : Fin n => σ → ℝ) ℂ →+ ℂ :=
    ContinuousMultilinearMap.applyAddHom (fun _ => x)
  change e (layers f n) = _
  rw [layers,map_sum]
  apply sum_congr rfl
  intro d hd
  rw [dite_eq_left (mem_level.mp hd)]
  change coeff d f * unitTerm d (mem_level.mp hd) (fun _ => x) = _
  rw [unitTerm_diag]

theorem layers_norm (f : MvPowerSeries σ ℂ) (n : ℕ) :
    ‖layers f n‖ ≤ ∑ d ∈ level σ n, ‖coeff d f‖ := by
  unfold layers
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [dite_eq_left (mem_level.mp hd),norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (unitTerm_norm _ _)

theorem Bound.layers_bound (hb : Bound f Finsupp.degree r C) (hr : 0 ≤ r) (n : ℕ) :
    ‖layers f n‖ * r^n ≤ C := by
  refine (mul_le_mul_of_nonneg_right (layers_norm f n) (pow_nonneg hr n)).trans ?_
  rw [sum_mul]
  refine le_trans ?_ (hb (level σ n))
  apply sum_le_sum
  intro d hd
  rw [mem_level.mp hd]

theorem Conv.layers_pos (h : Conv f) : 0 < (layers f).radius := by
  obtain ⟨r,hr,C,hb⟩ := h
  let s : ℝ≥0 := ⟨r,hr.le⟩
  have hs : 0 < s := hr
  exact (ENNReal.coe_pos.mpr hs).trans_le ((layers f).le_radius_of_bound C (hb.layers_bound hr.le))

theorem Conv.expansion (h : Conv f) : HasFPowerSeriesAt (eval f) (layers f) 0 := by
  apply ((layers f).hasFPowerSeriesOnBall h.layers_pos).hasFPowerSeriesAt.congr
  filter_upwards [h.homogeneous] with x hx
  change (∑' n, layers f n (fun _ => x)) = eval f x
  simp only [layers_diag]
  exact hx.tsum_eq

theorem Conv.analytic (h : Conv f) : AnalyticAt ℝ (eval f) 0 :=
  h.expansion.analyticAt

end UniqueCFT.Rigidity.Approx
end
