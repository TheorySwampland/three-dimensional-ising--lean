module

public import UniqueCFT.Entropy.Inner.Saturation.Family
import Mathlib.Order.Filter.ENNReal

/-! The two dyadic tails survive on a common subsequence. At this stage
one only has a lower bound, and the limit of a measured tail can still
be infinite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Fatou on the counting measure, in a form usable for either half
of the dyadic arm identity. -/
theorem hasSum_liminf {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {x : ℝ} {y : ℕ → ℝ}
    (hf : ∀ j i, 0 ≤ f j i) (hg : ∀ i, 0 ≤ g i)
    (hx : HasSum g x) (hy : ∀ j, HasSum (f j) (y j))
    (hl : ∀ i, ENNReal.ofReal (g i) ≤ liminf (fun j => ENNReal.ofReal (f j i)) atTop) :
    ENNReal.ofReal x ≤ liminf (fun j => ENNReal.ofReal (y j)) atTop := by
  have hb := lintegral_liminf_le (u := atTop) (μ := Measure.count)
    (fun j => measurable_of_countable (fun i => ENNReal.ofReal (f j i)))
  simp only [lintegral_count] at hb
  rw [← hx.tsum_eq,ENNReal.ofReal_tsum_of_nonneg hg hx.summable]
  refine (tsum_le_tsum (f := fun i => ENNReal.ofReal (g i)) (g := fun i =>
      liminf (fun j => ENNReal.ofReal (f j i)) atTop) hl).trans (hb.trans_eq ?_)
  exact congrArg (fun u : ℕ → ℝ≥0∞ => liminf u atTop) (funext fun j => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (hf j) (hy j).summable,(hy j).tsum_eq])

private theorem equalArm_lower {d : ℕ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hl : ENNReal.ofReal (D a a) ≤ liminf (fun j => ENNReal.ofReal (d j a a)) atTop) :
    ENNReal.ofReal (equalArm D a) ≤ liminf (fun j => ENNReal.ofReal (equalArm (d j) a)) atTop := by
  have he (f : ℝ → ℝ → ℝ) : ENNReal.ofReal (equalArm f a) =
      ENNReal.ofReal (2*a)⁻¹ * ENNReal.ofReal (f a a) := by
    rw [equalArm,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
  simp_rw [he]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left hl bot_le

theorem dyadic_tails_lower {D : ℝ → ℝ → ℝ} {d : ℕ → ℝ → ℝ → ℝ} {a g : ℝ}
    (hd : ∀ j, ArmLaw (d j) (armSlope (d j))) (hD : ArmLaw D g) (ha : 0 < a)
    (hl : ∀ i : ℤ, ENNReal.ofReal (D (2^i*a) (2^i*a)) ≤
      liminf (fun j => ENNReal.ofReal (d j (2^i*a) (2^i*a))) atTop) :
    ENNReal.ofReal (armSecant D a) ≤
      liminf (fun j => ENNReal.ofReal (armSecant (d j) a)) atTop ∧
    ENNReal.ofReal (armSlope D - armSecant D a) ≤
      liminf (fun j => ENNReal.ofReal (armSlope (d j) - armSecant (d j) a)) atTop := by
  constructor
  · refine hasSum_liminf (fun j i => equalArm_nonneg (hd j) (by positivity))
      (fun i => equalArm_nonneg hD (by positivity)) (dyadic_large hD ha)
      (fun j => dyadic_large (hd j) ha) ?_
    intro i
    apply equalArm_lower (by positivity)
    simpa only [zpow_natCast] using hl (↑i)
  · refine hasSum_liminf (fun j i => equalArm_nonneg (hd j) (by positivity))
      (fun i => equalArm_nonneg hD (by positivity)) (dyadic_small hD ha)
      (fun j => dyadic_small (hd j) ha) ?_
    intro i
    apply equalArm_lower (by positivity)
    simpa only [zpow_neg,zpow_natCast,inv_pow] using hl (-(↑(i+1 : ℕ) : ℤ))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {D : X → ℝ → ℝ → ℝ≥0∞} {d : ℕ → X → ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    {a g : ℝ}

/-- The fixed target needs to agree with the measured tangential contact
only almost everywhere, and the exceptional set may depend on the arms. -/
theorem LowerContact.extract_tails (h : LowerContact μ D d) (hd : ∀ j, ArmFamily (d j))
    (hq : ArmLaw q g) (he : ∀ a b, 0 < a → 0 < b → ∀ᵐ x ∂μ, D x a b = ENNReal.ofReal (q a b))
    (ha : 0 < a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ,
      ENNReal.ofReal (armSecant q a) ≤
        liminf (fun j => ENNReal.ofReal (armSecant (d (φ j) x) a)) atTop ∧
      ENNReal.ofReal (armSlope q - armSecant q a) ≤
        liminf (fun j => ENNReal.ofReal (armSlope (d (φ j) x) - armSecant (d (φ j) x) a))
          atTop := by
  let b (i : ℤ) := 2^i * a
  have hb (i) : 0 < b i := by unfold b; positivity
  obtain ⟨φ,hφ,hx⟩ := h.extract_table hb hb
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hx,ae_all_iff.mpr (fun i => he _ _ (hb i) (hb i))] with x hx he
  apply dyadic_tails_lower (fun j => (hd (φ j)).law x) hq ha
  exact fun i => (he i).symm.trans_le (hx i)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
