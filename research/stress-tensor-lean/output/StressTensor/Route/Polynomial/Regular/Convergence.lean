module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Passing from convergence in measure on each spatial fibre to convergence
of its integral. An eventual square bound suffices on the product space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory
open scoped Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {V : Measure X} {P : Measure Ω} [IsFiniteMeasure V] [IsFiniteMeasure P]
    {F : ℕ → X × Ω → ℝ} {G : X × Ω → ℝ} {C : ℝ}

/-- The probability of a large discrepancy is integrated across the observation ball. -/
theorem tendstoInMeasure_prod_of_ae (hm : ∀ n, Measurable (F n)) (hg : Measurable G)
    (ht : ∀ᵐ x ∂V, TendstoInMeasure P (fun n ω => F n (x,ω)) atTop (fun ω => G (x,ω))) :
    TendstoInMeasure (V.prod P) F atTop G := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  let S (n : ℕ) := {z : X × Ω | ε ≤ dist (F n z) (G z)}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const ((hm n).dist hg)
  have hfin : (∫⁻ _ : X, P Set.univ ∂V) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hu := tendsto_lintegral_of_dominated_convergence
    (μ := V) (F := fun n x => P (Prod.mk x ⁻¹' S n)) (f := fun _ => 0)
    (fun _ => P Set.univ) (fun n => measurable_measure_prodMk_left (hs n))
    (fun _ => Eventually.of_forall fun _ => measure_mono (Set.subset_univ _)) hfin
    (ht.mono fun _ hx => tendstoInMeasure_iff_dist.mp hx ε hε)
  rw [lintegral_zero] at hu
  exact hu.congr fun n => (Measure.prod_apply (hs n)).symm

variable {f : ℕ → Ω → ℝ} {g : Ω → ℝ}

omit [IsFiniteMeasure P] in
private theorem memLp_limit_of_square_bound (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) (ht : TendstoInMeasure P f atTop g)
    (hi : ∀ n, Integrable (fun ω => (f n ω)^2) P)
    (hb : ∀ᶠ n in atTop, (∫ ω, (f n ω)^2 ∂P) ≤ C) : MemLp g 2 P := by
  obtain ⟨s, hs, ha⟩ := ht.exists_seq_tendsto_ae
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun ω => f (s n) ω ^ 2) 1 P ≤ ENNReal.ofReal C := by
    filter_upwards [hs.tendsto_atTop.eventually hb] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hn
  have hl := Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun n => ((hf _).pow_const 2).aestronglyMeasurable)
    (hg.pow_const 2).aestronglyMeasurable (ha.mono fun _ hx => hx.pow 2)
  exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (memLp_one_iff_integrable.mp (hl.trans_lt ENNReal.ofReal_lt_top))

private theorem truncate_error (x y : ℝ) {R : ℝ} (hR : 0 < R) :
    |x - y| ≤ min |x - y| R + (2 / R) * (x ^ 2 + y ^ 2) := by
  rcases le_total |x-y| R with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  refine (le_add_of_nonneg_left hR.le : (2 / R) * (x ^ 2 + y ^ 2) ≤ _).trans' ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  calc
    _ ≤ |x-y| * |x-y| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (x-y)^2 := by rw [← sq, sq_abs]
    _ ≤ _ := by nlinarith [sq_nonneg (x+y)]

theorem l1_limit_of_square_bound (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (ht : TendstoInMeasure P f atTop g) (hi : ∀ n, Integrable (fun ω => (f n ω)^2) P)
    (hb : ∀ᶠ n in atTop, (∫ ω, (f n ω)^2 ∂P) ≤ C) :
    Integrable g P ∧ Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hl := memLp_limit_of_square_bound hf hg ht hi hb
  have hg' := hl.integrable (by norm_num)
  have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hl
  refine ⟨hg', Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let D := C + ∫ ω, g ω ^ 2 ∂P
  obtain ⟨R, hR⟩ := exists_gt (max (4 * D / ε) 0)
  have hpos := (le_max_right _ _).trans_lt hR
  have hsmall : 2 / R * D < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    linarith only [(div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hR)]
  let b (n : ℕ) (ω : Ω) := min |f n ω - g ω| R
  have hm (n : ℕ) : AEStronglyMeasurable (b n) P :=
    ((continuous_abs.measurable.comp ((hf n).sub hg)).min measurable_const).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖b n ω‖ ≤ R := Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b n ω from le_min (abs_nonneg _) hpos.le)]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ ω, b n ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    obtain ⟨v, _, hv⟩ := (ht.comp hu).exists_seq_tendsto_ae
    refine ⟨v, ?_⟩
    have ht' : ∀ᵐ ω ∂P, Tendsto (fun n => b (u (v n)) ω) atTop (𝓝 0) := by
      filter_upwards [hv] with ω hω
      simpa only [Function.comp_apply, sub_self, abs_zero, min_eq_left hpos.le, b] using
        (hω.sub_const (g ω)).abs.min (tendsto_const_nhds (x := R))
    have h := tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => hm _) (integrable_const _) (fun n => hd _) ht'
    rw [integral_zero] at h
    exact h
  filter_upwards [hb, hlim.eventually_lt_const (half_pos hε)] with n hn hlt
  have hi' := (integrable_const R).mono' (hm n) (hd n)
  have hf' := ((memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mpr
    (hi n)).integrable (by norm_num)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hle := integral_mono (hf'.sub hg').abs
    (hi'.add (((hi n).add hg2).const_mul (2 / R))) (fun ω => truncate_error (f n ω) (g ω) hpos)
  rw [integral_add' hi' (((hi n).add hg2).const_mul (2 / R)), integral_const_mul,
    integral_add' (hi n) hg2] at hle
  have hmD := mul_le_mul_of_nonneg_left (add_le_add_left hn (∫ ω, g ω ^ 2 ∂P))
    (by positivity : 0 ≤ 2 / R)
  exact hle.trans_lt ((add_lt_add hlt (hmD.trans_lt hsmall)).trans_eq (add_halves ε))

/-- Convergence on each spatial fibre and one uniform square moment give
convergence of the spatially averaged variable on the original law. -/
theorem tendstoInMeasure_integral_of_square_bound (hm : ∀ n, Measurable (F n))
    (hg : Measurable G)
    (ht : ∀ᵐ x ∂V, TendstoInMeasure P (fun n ω => F n (x,ω)) atTop (fun ω => G (x,ω)))
    (hi : ∀ n, Integrable (fun z => F n z ^ 2) (V.prod P))
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂V, (∫ ω, F n (x,ω) ^ 2 ∂P) ≤ C) :
    TendstoInMeasure P (fun n ω => ∫ x, F n (x,ω) ∂V) atTop (fun ω => ∫ x, G (x,ω) ∂V) := by
  have hsq : ∀ᶠ n in atTop, (∫ z, F n z ^ 2 ∂V.prod P) ≤ ∫ _ : X, C ∂V := by
    filter_upwards [hb] with n hn
    rw [integral_prod _ (hi n)]
    exact integral_mono_ae (hi n).integral_prod_left (integrable_const _) hn
  obtain ⟨hg', hl⟩ := l1_limit_of_square_bound hm hg
    (tendstoInMeasure_prod_of_ae hm hg ht) hi hsq
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  have he := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => bot_le) ?_
  intro n
  have hf := ((memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr
    (hi n)).integrable (by norm_num)
  have h := hf.integral_prod_right.sub hg'.integral_prod_right
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm h]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_prod_symm (fun z => |F n z - G z|) (hf.sub hg').abs]
  refine integral_mono_ae h.norm (hf.sub hg').abs.integral_prod_right ?_
  filter_upwards [hf.prod_left_ae, hg'.prod_left_ae] with ω hfω hgω
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← integral_sub hfω hgω]
  exact abs_integral_le_integral_abs

end StressTensor.Route
end
