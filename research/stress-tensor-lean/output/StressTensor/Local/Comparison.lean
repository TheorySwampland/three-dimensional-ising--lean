module

public import StressTensor.Local.Fit
public import StressTensor.Local.Update
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weak convergence of one score tested on varying signed report
densities. Only undifferentiated densities have to be strongly Cauchy.
The Gaussian couplings can be chosen separately for every pair of grids. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology RealInnerProductSpace

section Common

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {U : Z → X} {V : Z → Y} {p q : X → ℝ} {r t S : Y → ℝ}
    {A B D ε η : ℝ}

theorem integral_pull (h : MeasurePreserving U ρ μ) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) : (∫ y, f (U y) ∂ρ) = ∫ x, f x ∂μ := by
  have he := h.map_eq
  rw [← he] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

/-- Compare a signed reading on the moving report with a harmonic
fitted at one fixed report. The new score is never differentiated. -/
theorem compare_pair (hu : MeasurePreserving U ρ μ) (hv : MeasurePreserving V ρ ν)
    (hr : MemLp r 2 ν) (ht : MemLp t 2 ν) (hs : L2Bound ν S A)
    (hp : L2Bound ρ (fun y => r (V y) - p (U y)) η)
    (hq : L2Bound ρ (fun y => t (V y) - q (U y)) ε)
    {g : X → ℝ} (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ x, |g x| ≤ B)
    (hfit : L2Bound μ (fun x => q x - p x * g x) D) :
    |(∫ y, S y * t y ∂ν) - (∫ z, S (V z) * (r (V z) * g (U z)) ∂ρ)| ≤
      A * (ε + D + B * η) := by
  have hm := (hg.comp hu.measurable).aestronglyMeasurable (μ := ρ)
  have hdiff := l2_mul_bounded hp hm hB (fun z => hb (U z))
  have h₁ : L2Bound ρ (fun z => t (V z) - r (V z) * g (U z)) (ε + D + B * η) := by
    refine ((hq.add (hfit.comp hu)).sub hdiff).congr ?_
    exact Eventually.of_forall fun z => by simp only [Function.comp_apply]; ring
  have h₂ := hs.memLp.comp_measurePreserving hv
  have h₃ : L2Bound ρ (fun z => r (V z) * g (U z)) (B * ‖hr.toLp r‖) :=
    l2_mul_bounded ((show L2Bound ν r ‖hr.toLp r‖ from ⟨hr,le_rfl⟩).comp hv)
      hm hB (fun z => hb (U z))
  rw [← integral_pull hv (f := fun y => S y * t y) (hs.memLp.integrable_mul ht).aestronglyMeasurable,
    ← integral_sub (show Integrable (fun z => S (V z) * t (V z)) ρ from
      h₂.integrable_mul (ht.comp_measurePreserving hv))
      (show Integrable (fun z => S (V z) * (r (V z) * g (U z))) ρ from
        h₂.integrable_mul h₃.memLp)]
  simp only [← mul_sub]
  exact pair_l2 (hs.comp hv) h₁

end Common

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (ρ : ∀ n, Measure (Z n)) (U : ∀ n, Z n → E) (Y : ∀ n, Z n → ℝ)

/-- Convergence of single modes is enough for every harmonic. -/
theorem harmonic_limit (hu : ∀ n, Measurable (U n))
    (hy : ∀ᶠ n in atTop, Integrable (Y n) (ρ n))
    (hw : ∀ (v : E) (a : ℝ), ∃ l : ℝ, Tendsto
      (fun n => ∫ z, Y n z * Real.cos (⟪U n z,v⟫ + a) ∂ρ n) atTop (𝓝 l))
    {f : E → ℝ} (hf : Harmonic f) :
    ∃ l : ℝ, Tendsto (fun n => ∫ z, Y n z * f (U n z) ∂ρ n) atTop (𝓝 l) := by
  have hi (n) (hn : Integrable (Y n) (ρ n)) {g : E → ℝ} (hg : Harmonic g) :
      Integrable (fun z => Y n z * g (U n z)) (ρ n) := by
    obtain ⟨B,hB⟩ := hg.bounded
    exact hn.mul_bdd (c := B) ((hg.continuous.measurable.comp (hu n)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB (U n z))
  induction hf with
  | wave v a => exact hw v a
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨l,hl⟩ := ih₁
    obtain ⟨r,hr⟩ := ih₂
    refine ⟨l+r, (hl.add hr).congr' ?_⟩
    filter_upwards [hy] with n hn
    simp_rw [mul_add]
    exact (integral_add (hi n hn h₁) (hi n hn h₂)).symm
  | scale c _ ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨c*l, (hl.const_mul c).congr fun n => ?_⟩
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_left_comm _ _ _

end Weak
end StressTensor.Local
end
