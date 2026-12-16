module

public import UniqueCFT.Conformal.Domain.PlaneTransfer

/-! Bounded truncations of a real plane reading converge in the graph
on every vector for which the unbounded product exists. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Entropy.Planar
open scoped InnerProductSpace Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

theorem norm_sq (y : Lp ℂ 2 μ) : ‖y‖^2 = ∫ ω, ‖y ω‖^2 ∂μ := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] using!
    (MeasureTheory.L2.inner_def (𝕜 := ℂ) y y)

def truncate (n : ℕ) (r : ℝ) := max (-(n : ℝ)) (min n r)

theorem truncate_bound (n : ℕ) (r : ℝ) : |truncate n r| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩

theorem truncate_error (n : ℕ) (r : ℝ) : |truncate n r - r| ≤ |r| := by
  unfold truncate
  have hn : 0 ≤ (n : ℝ) := by positivity
  rw [abs_le]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h, max_eq_right (le_min (by linarith) (by linarith))]
    constructor <;> linarith [le_min hn h, min_le_right (n : ℝ) r]
  · rw [abs_of_nonpos h, min_eq_right (h.trans hn)]
    constructor <;> linarith [le_max_right (-(n : ℝ)) r, max_le (neg_nonpos.mpr hn) h]

theorem truncate_eventually (r : ℝ) : ∀ᶠ n in atTop, truncate n r = r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |r|)] with n hn
  rw [truncate, min_eq_right (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1]

theorem record {f : Lp ℝ 2 μ} (hf : AEStronglyMeasurable[m] f μ) (n : ℕ) :
    RecordBound μ m (fun ω => truncate n (f ω)) :=
  ⟨(show Continuous (truncate n) by unfold truncate; fun_prop).comp_aestronglyMeasurable hf,
    n, Eventually.of_forall fun _ => truncate_bound _ _⟩

variable [Fact (m ≤ m₀)] {f : Lp ℝ 2 μ} {x y : Space m μ}

theorem Product.truncate_limit (h : Product f x y) (hf : AEStronglyMeasurable[m] f μ) :
    Tendsto (fun n => (record hf n).op x) atTop (𝓝 y) := by
  let z (n : ℕ) := (record hf n).op x - y
  let F (n : ℕ) (ω : Ω) := ‖(z n).val ω‖ ^ 2
  have he (n : ℕ) : ∀ᵐ ω ∂μ, (z n).val ω = (truncate n (f ω) - f ω) • x.val ω := by
    filter_upwards [Lp.coeFn_sub ((record hf n).op x).val y.val,
      (record hf n).op_smul x, h] with ω hz hx hy
    change ((((record hf n).op x).val - y.val : Lp ℂ 2 μ) : Ω → ℂ) ω = _
    rw [hz, Pi.sub_apply, hx, hy, sub_smul]
    rfl
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ ‖y.val ω‖^2 := by
    filter_upwards [he n, h] with ω hz hy
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _), hz, hy]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (truncate_error _ _) (norm_nonneg _)) 2
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [truncate_eventually (f ω)] with n hn
    simp [F, hω n, hn]
  have hlim := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => 0)
    (fun ω => ‖y.val ω‖^2) (fun n => ((Lp.memLp (z n).val).integrable_norm_pow
      (p := 2) (by decide)).aestronglyMeasurable)
    ((Lp.memLp y.val).integrable_norm_pow (p := 2) (by decide)) hb hl
  rw [integral_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := hlim.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr (fun n => ?_)
  change Real.sqrt (∫ ω, ‖(z n).val ω‖^2 ∂μ) = ‖(z n).val‖
  rw [← norm_sq, Real.sqrt_sq (norm_nonneg _)]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
