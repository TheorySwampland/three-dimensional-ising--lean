module

public import StressTensor.Route.Polynomial.Regular.Convergence

/-! Closed second-moment bounds and simultaneous operations on finitely
many observations converging in measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}

theorem memLp_square_bound (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) (ht : TendstoInMeasure P f atTop g)
    (hi : ∀ n, Integrable (fun ω => (f n ω)^2) P)
    (hb : ∀ᶠ n in atTop, (∫ ω, (f n ω)^2 ∂P) ≤ C) :
    MemLp g 2 P ∧ (∫ ω, (g ω)^2 ∂P) ≤ C := by
  obtain ⟨s, hs, ha⟩ := ht.exists_seq_tendsto_ae
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun ω => f (s n) ω ^ 2) 1 P ≤ ENNReal.ofReal C := by
    filter_upwards [hs.tendsto_atTop.eventually hb] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hn
  have hl := Lp.eLpNorm_le_of_ae_tendsto hbound
    (fun _ => ((hf _).pow_const 2).aestronglyMeasurable)
    (hg.pow_const 2).aestronglyMeasurable (ha.mono fun _ hx => hx.pow 2)
  have hg2 : Integrable (fun ω => g ω ^ 2) P :=
    memLp_one_iff_integrable.mp (hl.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg2, ?_⟩
  obtain ⟨n, hn⟩ := hb.exists
  have hC := (integral_nonneg (fun ω => sq_nonneg (f n ω))).trans hn
  rw [eLpNorm_one_eq_lintegral_eNorm hg2.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hg2, ENNReal.ofReal_le_ofReal_iff hC] at hl
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hl

variable [IsFiniteMeasure P]

theorem tendstoInMeasure_pow (hf : ∀ n, Measurable (f n))
    (ht : TendstoInMeasure P f atTop g) (k : ℕ) :
    TendstoInMeasure P (fun n ω => (f n ω)^k) atTop (fun ω => (g ω)^k) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((hf n).pow_const k).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨u, hu, he⟩ := (ht.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨u, hu, he.mono fun _ hx => hx.pow k⟩

variable {α : Type*} {F : α → ℕ → Ω → ℝ} {G : α → Ω → ℝ}

omit [IsFiniteMeasure P] in
theorem simultaneous_subsequence (ht : ∀ i, TendstoInMeasure P (F i) atTop (G i))
    (s : Finset α) : ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (fun n => F i (u n) ω) atTop (𝓝 (G i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, Eventually.of_forall (by simp)⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨v, hv, hi⟩ := ((ht i).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨u ∘ v, hu.comp hv, ?_⟩
    filter_upwards [he, hi] with ω heω hiω
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hiω
    exact (heω j hj).comp hv.tendsto_atTop

variable [Fintype α]

theorem tendstoInMeasure_apply (hf : ∀ i n, Measurable (F i n))
    (ht : ∀ i, TendstoInMeasure P (F i) atTop (G i))
    {φ : (α → ℝ) → ℝ} (hc : Continuous φ) :
    TendstoInMeasure P (fun n ω => φ (fun i => F i n ω)) atTop (fun ω => φ (fun i => G i ω)) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (hc.measurable.comp (Measurable.of_eval (f := fun ω i => F i n ω) (fun i => hf i n))).aestronglyMeasurable)).mpr ?_
  intro s hs
  obtain ⟨u, hu, he⟩ := simultaneous_subsequence
    (fun i => (ht i).comp hs.tendsto_atTop) Finset.univ
  refine ⟨u, hu, ?_⟩
  filter_upwards [he] with ω hω
  exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun i => hω i (Finset.mem_univ i))

theorem tendstoInMeasure_prod (hf : ∀ i n, Measurable (F i n))
    (ht : ∀ i, TendstoInMeasure P (F i) atTop (G i)) :
    TendstoInMeasure P (fun n ω => ∏ i, F i n ω) atTop (fun ω => ∏ i, G i ω) :=
  tendstoInMeasure_apply hf ht (φ := fun y => ∏ i, y i)
    (continuous_finsetProd _ (fun i _ => continuous_apply i))

theorem tendstoInMeasure_sum (hf : ∀ i n, Measurable (F i n))
    (ht : ∀ i, TendstoInMeasure P (F i) atTop (G i)) :
    TendstoInMeasure P (fun n ω => ∑ i, F i n ω) atTop (fun ω => ∑ i, G i ω) :=
  tendstoInMeasure_apply hf ht (φ := fun y => ∑ i, y i)
    (continuous_finsetSum _ (fun i _ => continuous_apply i))

end StressTensor.Route
end
