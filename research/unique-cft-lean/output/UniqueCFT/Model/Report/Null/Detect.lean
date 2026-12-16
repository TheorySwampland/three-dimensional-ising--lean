module

public import UniqueCFT.Model.Report.Null.Decay
public import UniqueCFT.Conformal.Radial.Essential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonzero radial coordinate is detected by testing with a
bounded sphere state at arbitrarily large radius. This precludes
any such component in an observation with rapid exterior decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {u : Ambient μ} {v : Space μ}

private theorem weighted_zero {F : ℕ → ℝ} (hd : 0 ≤ d)
    (h : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, (1+(k:ℝ))^n * |F k| ≤ C) :
    Tendsto (fun k : ℕ => (8*(k:ℝ))^d * F k) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_ge d
  obtain ⟨C,_,hc⟩ := h (n+1)
  have ht := (tendsto_const_nhds (x := 8^n*C)).div_atTop
    (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_natCast_atTop_atTop)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hc] with k hk
  have he : (8*(k:ℝ))^d ≤ (8*(1+(k:ℝ)))^n := by
    rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by linarith) hd).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) k]) hn)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by positivity) d)]
  refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < 1+(k:ℝ)),mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (8:ℝ)^n))

theorem decay_coordinate (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hd : 0 ≤ d) (hu : RemoteDecay u) (hv : HasCoordinate hcf.1 d u v) : v = 0 := by
  have hp : component hcf.1 d v = v := by
    have ht := ((component hcf.1 d).continuous.tendsto v).comp hv
    apply tendsto_nhds_unique ht
    refine hv.congr fun r => ?_
    simp only [Function.comp_apply,coordinate_apply,map_smul,
      component_self _ (component_mode hμ hcf _ _)]
  have hm : Mode hcf.1 d v := hp ▸ component_mode hμ hcf d v
  obtain ⟨C,hC,hb⟩ := mode_bound hμ hcf.1 d
  let B := C*‖v‖+1
  have hB : 0 < B := by unfold B; positivity
  let f := fun k : ℕ => move hcf.1 (-Real.log (8*(k:ℝ))) v.val
  have hg (k : ℕ) (hk : 0 < k) : f k ∈ localSpace μ (outside (8*(k:ℝ))) := by
    have hh := move_outside hcf.1 v.property.2 (-Real.log (8*(k:ℝ)))
    rwa [neg_neg,Real.exp_log (by positivity : 0 < 8*(k:ℝ)),mul_one] at hh
  have hbound (k : ℕ) : ∀ᵐ X ∂μ.toMeasure, |f k X| ≤ B := by
    let t := -Real.log (8*(k:ℝ))
    have he := (sample_preserving hcf.1 t).quasiMeasurePreserving.ae (hb v hm)
    filter_upwards [move_ae hcf.1 t v.val,he] with X hx h
    change |move hcf.1 t v.val X| ≤ B
    rw [hx]
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hz : Tendsto (fun k : ℕ => (8*(k:ℝ))^d * ⟪u,f k⟫) atTop (𝓝 0) := by
    apply weighted_zero hd
    intro n
    obtain ⟨M,hM,h⟩ := hu B hB n
    refine ⟨M,hM,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with k hh hk
    exact hh _ (hg k hk) (hbound k)
  have ht := hv.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : 0 < (8:ℝ)))
  have he : ⟪v,v⟫ = 0 := tendsto_nhds_unique
    (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v)))
    (hz.congr fun k => (coordinate_inner hcf.1 d _ u hm).symm)
  exact inner_self_eq_zero.mp he

end UniqueCFT.Report.Null
end
