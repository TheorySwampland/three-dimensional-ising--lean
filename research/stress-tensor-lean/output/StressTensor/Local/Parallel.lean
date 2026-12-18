module

public import StressTensor.Local.Cross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two experiments with different observation grids give the same
asymptotic reading when they agree on every frozen frequency. The
bounded harmonic used in the comparison is fitted only on the first
grid and is then tested on both. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology RealInnerProductSpace

section Modes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z W : ℕ → Type*} [∀ n, MeasurableSpace (Z n)] [∀ n, MeasurableSpace (W n)]
    {ρ : ∀ n, Measure (Z n)} {ρ' : ∀ n, Measure (W n)}
    {U : ∀ n, Z n → E} {U' : ∀ n, W n → E}
    {Y : ∀ n, Z n → ℝ} {Y' : ∀ n, W n → ℝ}

private theorem split_mode {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {U : Z → E} {Y : Z → ℝ} (hu : Measurable U) (hy : Integrable Y ρ)
    {f g : E → ℝ} (hf : Harmonic f) (hg : Harmonic g) :
    (∫ z, Y z * (f (U z) + g (U z)) ∂ρ) =
      (∫ z, Y z * f (U z) ∂ρ) + ∫ z, Y z * g (U z) ∂ρ := by
  have hi {t : E → ℝ} (ht : Harmonic t) : Integrable (fun z => Y z * t (U z)) ρ := by
    obtain ⟨B,hB⟩ := ht.bounded
    exact hy.mul_bdd (c := B) ((ht.continuous.measurable.comp hu).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB (U z))
  simp_rw [mul_add]
  exact integral_add (hi hf) (hi hg)

theorem parallel_harmonic (hu : ∀ n, Measurable (U n)) (hu' : ∀ n, Measurable (U' n))
    (hy : ∀ᶠ n in atTop, Integrable (Y n) (ρ n)) (hy' : ∀ᶠ n in atTop, Integrable (Y' n) (ρ' n))
    (hw : ∀ (v : E) (a : ℝ), Tendsto (fun n =>
      (∫ z, Y n z * Real.cos (⟪U n z,v⟫ + a) ∂ρ n) -
      (∫ z, Y' n z * Real.cos (⟪U' n z,v⟫ + a) ∂ρ' n)) atTop (𝓝 0))
    {f : E → ℝ} (hf : Harmonic f) :
    Tendsto (fun n => (∫ z, Y n z * f (U n z) ∂ρ n) -
      (∫ z, Y' n z * f (U' n z) ∂ρ' n)) atTop (𝓝 0) := by
  induction hf with
  | wave v a => exact hw v a
  | add h₁ h₂ ih₁ ih₂ =>
    have ht := ih₁.add ih₂
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hy,hy'] with n hn hn'
    rw [split_mode (hu n) hn h₁ h₂, split_mode (hu' n) hn' h₁ h₂]
    ring
  | scale c _ ih =>
    have ht := ih.const_mul c
    rw [mul_zero] at ht
    refine ht.congr fun n => ?_
    simp only [mul_left_comm _ c,integral_const_mul,mul_sub]

end Modes

variable {E F : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] [∀ n, MeasurableSpace (F n)]
    {Z W : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)] [∀ m n, MeasurableSpace (W m n)]
    {μ : ∀ n, Measure (E n)} {μ' : ∀ n, Measure (F n)}
    {ρ : ∀ m n, Measure (Z m n)} {ρ' : ∀ m n, Measure (W m n)}
    {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → E n}
    {U' : ∀ m n, W m n → E m} {V' : ∀ m n, W m n → F n}
    {p q S : ∀ n, E n → ℝ} {p' q' S' : ∀ n, F n → ℝ} {A A' : ℝ}

theorem parallel_limit
    (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (μ n))
    (hu' : ∀ m n, MeasurePreserving (U' m n) (ρ' m n) (μ m))
    (hv' : ∀ m n, MeasurePreserving (V' m n) (ρ' m n) (μ' n))
    (hA : 0 < A) (hA' : 0 < A')
    (hb : ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧ Continuous (q n) ∧
      MemLp (p n) 2 (μ n) ∧ MemLp (q n) 2 (μ n) ∧
      L2Bound (μ n) (S n) A ∧ L2Bound (μ n) (fun x => q n x ^ 2 / p n x) A)
    (hb' : ∀ᶠ n in atTop, MemLp (p' n) 2 (μ' n) ∧ MemLp (q' n) 2 (μ' n) ∧
      L2Bound (μ' n) (S' n) A')
    (hp : CauchyDensity ρ U V p) (hq : CauchyDensity ρ U V q)
    (hp' : CrossDensity ρ' U' V' p p') (hq' : CrossDensity ρ' U' V' q q')
    (hw : ∀ m (v : E m) (a : ℝ), Tendsto (fun n =>
      (∫ z, (S n (V m n z) * p n (V m n z)) * Real.cos (⟪U m n z,v⟫ + a) ∂ρ m n) -
      (∫ z, (S' n (V' m n z) * p' n (V' m n z)) * Real.cos (⟪U' m n z,v⟫ + a) ∂ρ' m n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (∫ y, S n y * q n y ∂μ n) - (∫ y, S' n y * q' n y ∂μ' n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (8*(A+A'))
  let B := A / δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hB : 0 < B := by unfold B; positivity
  have hB' : 0 < B+1 := by positivity
  let η := δ/(B+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨m,⟨hpc,hpos,hqc,hp₂,_,_,hr⟩,hP,hQ,hP',hQ'⟩ :=
    (hb.and ((hp η hη).and ((hq δ hδ).and ((hp' η hη).and (hq' δ hδ))))).exists
  obtain ⟨g,hg,hgB,hg₂⟩ := Harmonic.fit_ratio hp₂ hpc hpos hqc hr hB hδ
  let Y (n : ℕ) (z : Z m n) := S n (V m n z) * p n (V m n z)
  let Y' (n : ℕ) (z : W m n) := S' n (V' m n z) * p' n (V' m n z)
  have hy : ∀ᶠ n in atTop, Integrable (Y n) (ρ m n) := by
    filter_upwards [hb] with n hn
    obtain ⟨_,_,_,hpn,_,hsn,_⟩ := hn
    exact (hsn.comp (hv m n)).memLp.integrable_mul (hpn.comp_measurePreserving (hv m n))
  have hy' : ∀ᶠ n in atTop, Integrable (Y' n) (ρ' m n) := by
    filter_upwards [hb'] with n hn
    exact (hn.2.2.comp (hv' m n)).memLp.integrable_mul (hn.1.comp_measurePreserving (hv' m n))
  have hl := parallel_harmonic (fun n => (hu m n).measurable)
    (fun n => (hu' m n).measurable) hy hy' (hw m) hg
  filter_upwards [hb,hb',hP,hQ,hP',hQ',Metric.tendsto_nhds.mp hl (ε/2) (by positivity)]
    with n hn hn' hp₁ hq₁ hp₂' hq₂ he
  obtain ⟨_,_,_,hpn,hqn,hsn,_⟩ := hn
  have h₁ := compare_pair (hu m n) (hv m n) hpn hqn hsn hp₁ hq₁
    hg.continuous.measurable hB'.le hgB hg₂
  have h₂ := compare_pair (hu' m n) (hv' m n) hn'.1 hn'.2.1 hn'.2.2 hp₂' hq₂
    hg.continuous.measurable hB'.le hgB hg₂
  have hsum : A * (δ + (B⁻¹ * A + δ) + (B+1) * η) +
      A' * (δ + (B⁻¹ * A + δ) + (B+1) * η) = ε/2 := by
    rw [← add_mul,show (B+1)*η = δ from mul_div_cancel₀ _ hB'.ne',
      show B⁻¹ * A = δ by unfold B; field_simp]
    have hp₀ : 0 < A+A' := by positivity
    unfold δ
    field_simp
    ring
  simp only [Real.dist_eq, sub_zero, Y,Y',mul_assoc] at he ⊢
  rw [abs_lt] at he ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁,h₂,hsum,he]

end StressTensor.Local
end
