module

public import StressTensor.Route.Polynomial.Regular.Fatou

/-! A bounded observable on the common probability space can be inserted
after passing to the limit. A square bound is only needed along a tail,
and the chosen representative of the limit is immaterial. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ}

theorem l1_limit_of_eventual_square_bound (hf : ∀ n, Measurable (f n))
    (ht : TendstoInMeasure P f atTop g)
    (hb : ∀ᶠ n in atTop, Integrable (fun ω => f n ω ^ 2) P ∧
      (∫ ω, f n ω ^ 2 ∂P) ≤ C) :
    MemLp g 2 P ∧ (∫ ω, g ω ^ 2 ∂P) ≤ C ∧
      Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hg := ht.aemeasurable (fun n => (hf n).aemeasurable)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hN' (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have ht' := (ht.congr_right hg.ae_eq_mk).comp (tendsto_add_atTop_nat N)
  obtain ⟨hm, hc⟩ := memLp_square_bound (fun n => hf (n+N)) hg.measurable_mk
    ht' (fun n => (hN' n).1) (Eventually.of_forall fun n => (hN' n).2)
  have hl := (l1_limit_of_square_bound (fun n => hf (n+N)) hg.measurable_mk
    ht' (fun n => (hN' n).1) (Eventually.of_forall fun n => (hN' n).2)).2
  refine ⟨hm.ae_eq hg.ae_eq_mk.symm, ?_, ?_⟩
  · exact (integral_congr_ae
      (hg.ae_eq_mk.mono fun _ he => congrArg (fun x : ℝ => x ^ 2) he)).trans_le hc
  rw [← tendsto_add_atTop_iff_nat N]
  refine hl.congr fun n => integral_congr_ae ?_
  filter_upwards [hg.ae_eq_mk] with ω hω
  simp only [hω]

theorem weighted_limit (hf : ∀ n, Measurable (f n))
    (ht : TendstoInMeasure P f atTop g)
    (h : ∃ C : ℝ, ∀ᶠ n in atTop, Integrable (fun ω => f n ω ^ 2) P ∧
      (∫ ω, f n ω ^ 2 ∂P) ≤ C) :
    MemLp g 2 P ∧ ∀ u : Ω → ℝ, AEStronglyMeasurable u P →
      (∃ B : ℝ, ∀ᵐ ω ∂P, |u ω| ≤ B) →
      Tendsto (fun n => ∫ ω, u ω * f n ω ∂P) atTop (𝓝 (∫ ω, u ω * g ω ∂P)) := by
  obtain ⟨_, hb⟩ := h
  obtain ⟨hg, _, hl⟩ := l1_limit_of_eventual_square_bound hf ht hb
  refine ⟨hg, ?_⟩
  rintro u hu ⟨B, hB⟩
  have huB : ∀ᵐ ω ∂P, ‖u ω‖ ≤ B := hB
  have hgi := hg.integrable (by norm_num)
  have hlim := hl.const_mul B
  rw [mul_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with n hn
  have hi := ((memLp_two_iff_integrable_sq (hf n).aestronglyMeasurable).mpr
    hn.1).integrable (by norm_num)
  rw [← integral_sub (hi.bdd_mul hu huB) (hgi.bdd_mul hu huB), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi.sub hgi).abs.const_mul B) ?_
  filter_upwards [hB] with ω hω
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

end StressTensor.Route
end
