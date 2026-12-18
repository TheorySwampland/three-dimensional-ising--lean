module

public import StressTensor.Affine.Posterior.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Transport a real moment, of either sign, under a changing exterior
report law. The limiting density stays strictly positive, so Fatou applies
also to the inverse moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory Filter UniqueCFT.Observation
open scoped Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {u g : X → ℝ} {q f : ℕ → X → ℝ} {p K : ℝ}

theorem moment_limit (hK : 0 ≤ K) (hu : IsDensity μ u) (hg : Measurable g)
    (hg' : ∀ x, 0 < g x) (hf : ∀ n, Measurable (f n)) (hf' : ∀ n x, 0 < f n x)
    (hq : ∀ n, IsDensity μ (q n)) (mq : ∀ n, Measurable (q n))
    (ht : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hs : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb : ∀ n, RpowBound (densityMeasure μ (q n)) (f n) p K) :
    RpowBound (densityMeasure μ u) g p K := by
  let F (n : ℕ) (x : X) := q n x * f n x ^ p
  let G (x : X) := u x * g x ^ p
  have hm (n : ℕ) : Measurable (F n) := (mq n).mul ((hf n).pow_const p)
  have hG : AEMeasurable G μ :=
    hu.integrable.aemeasurable.mul ((hg.pow_const p).aemeasurable)
  have hG0 : 0 ≤ᵐ[μ] G := hu.positive.mono fun x hx =>
    mul_nonneg hx.le (Real.rpow_nonneg (hg' x).le _)
  have hl : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal K := by
    have he (x : X) : Tendsto (fun n => ENNReal.ofReal (F n x)) atTop
        (𝓝 (ENNReal.ofReal (G x))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((ht x).mul ((hs x).rpow_const (p := p) (Or.inl (hg' x).ne')))
    refine le_trans (lintegral_mono fun x => (he x).liminf_eq.symm.le) ?_
    refine (lintegral_liminf_le (u := atTop) (fun n => (hm n).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall ?_)))
    intro n
    have hi : Integrable (F n) μ :=
      ((hq n).integrable_densityMeasure_iff _).mp (hb n).integrable
    have hn : 0 ≤ᵐ[μ] F n := (hq n).positive.mono fun x hx =>
      mul_nonneg hx.le (Real.rpow_nonneg (hf' n x).le _)
    have hh := (hb n).integral_le
    rw [(hq n).integral_densityMeasure] at hh
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal hh
  have hi : Integrable G μ := ⟨hG.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hG0).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(hu.integrable_densityMeasure_iff _).mpr hi, ?_⟩
  rw [hu.integral_densityMeasure]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hG0, ENNReal.ofReal_le_ofReal_iff hK] at hl
  exact hl

variable [SFinite μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]

theorem first_density (hu : IsDensity μ u) : IsDensity (μ.prod ρ) (fun z => u z.1) := by
  refine ⟨Measure.quasiMeasurePreserving_fst.ae hu.positive, hu.integrable.comp_fst ρ, ?_⟩
  rw [integral_fun_fst, hu.integral_eq_one, probReal_univ, one_smul]

omit [SFinite μ] in
theorem first_law (hu : IsDensity μ u) :
    densityMeasure (μ.prod ρ) (fun z => u z.1) = (densityMeasure μ u).prod ρ := by
  rw [densityMeasure, densityMeasure, prod_withDensity_left₀
    hu.integrable.aemeasurable.ennreal_ofReal]

theorem product_limit {v : X × Y → ℝ} {F : ℕ → X × Y → ℝ}
    (hK : 0 ≤ K) (hu : IsDensity μ u) (hv : Measurable v)
    (hv' : ∀ x, 0 < v x) (hf : ∀ n, Measurable (F n)) (hf' : ∀ n x, 0 < F n x)
    (hq : ∀ n, IsDensity μ (q n)) (mq : ∀ n, Measurable (q n))
    (ht : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    (hs : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (v x)))
    (hb : ∀ n, RpowBound ((densityMeasure μ (q n)).prod ρ) (F n) p K) :
    RpowBound ((densityMeasure μ u).prod ρ) v p K := by
  rw [← first_law ρ hu]
  refine moment_limit (X := X × Y) (μ := μ.prod ρ) (g := v) (f := F)
    (p := p) (K := K) (q := fun n (z : X × Y) => q n z.1) (u := fun z => u z.1)
    hK (first_density ρ hu) hv hv' hf hf'
    (fun n => first_density ρ (hq n)) (fun n => (mq n).comp measurable_fst)
    (fun z => ht z.1) hs ?_
  intro n
  rw [first_law ρ (hq n)]
  exact hb n

end StressTensor.Affine.Posterior
end
