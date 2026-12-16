module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform averaging over dyadic angular sectors. At fixed angle θ
the lower edge b is uniform on [θ/2, θ). Extending the upper edge of
this interval by θ g(θ)/2 costs exactly g(θ) in the integrated bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Sector

open MeasureTheory Set Filter Real
open scoped Classical

def edges (g : ℝ → ℝ) (θ : ℝ) := Ico (θ/2) (θ + θ * g θ / 2)

def reading (g F : ℝ → ℝ) (b θ : ℝ) :=
  if b ∈ edges g θ then 2 / θ * F θ else 0

variable {g F : ℝ → ℝ} {T θ b : ℝ}

theorem reading_measurable (hg : Measurable g) (hf : Measurable F) :
    Measurable (Function.uncurry (reading g F)) := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ edges g z.2} :=
    (measurableSet_le (measurable_snd.div_const _) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.add
        ((measurable_snd.mul (hg.comp measurable_snd)).div_const _)))
  exact Measurable.ite hs ((measurable_const.div measurable_snd).mul
    (hf.comp measurable_snd)) measurable_const

theorem reading_nonneg (g : ℝ → ℝ) (b : ℝ) (hθ : 0 < θ) (hf : 0 ≤ F θ) :
    0 ≤ reading g F b θ := by
  unfold reading
  split
  · exact mul_nonneg (div_pos two_pos hθ).le hf
  exact le_rfl

theorem reading_section (g F : ℝ → ℝ) (θ : ℝ) :
    (fun b => reading g F b θ) = (edges g θ).indicator (fun _ => 2 / θ * F θ) := by
  ext b
  simp only [reading,indicator]

theorem reading_mass (F : ℝ → ℝ) (hθ : 0 < θ) (hg : 0 ≤ g θ) :
    (∫ b, reading g F b θ) = (1 + g θ) * F θ := by
  have hn : θ/2 ≤ θ + θ * g θ / 2 :=
    (half_le_self hθ.le).trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg hθ.le hg) two_pos.le))
  rw [reading_section, edges, integral_indicator measurableSet_Ico, setIntegral_const,
    volume_real_Ico, max_eq_left (sub_nonneg.mpr hn), smul_eq_mul]
  field_simp
  ring

/-- Fubini is justified by the exact length of each section. No
integrability of the quotient F(θ)/θ is required. -/
theorem reading_fubini (hg : Measurable g) (hf : Measurable F)
    (hn : ∀ θ ∈ Ioc 0 T, 0 ≤ g θ ∧ 0 ≤ F θ)
    (hi : IntegrableOn (fun θ => (1 + g θ) * F θ) (Ioc 0 T)) :
    Integrable (Function.uncurry (reading g F)) (volume.prod (volume.restrict (Ioc 0 T))) ∧
      (∫ b, ∫ θ in Ioc 0 T, reading g F b θ) =
        ∫ θ in Ioc 0 T, (1 + g θ) * F θ := by
  have hm := reading_measurable hg hf
  have hj : Integrable (Function.uncurry (reading g F))
      (volume.prod (volume.restrict (Ioc 0 T))) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun θ => ?_
      simp only [Function.uncurry_apply_pair]
      rw [reading_section, edges]
      exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
    · apply hi.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hk := hn θ hθ
      simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (reading_nonneg g _ hθ.1 hk.2)]
      exact (reading_mass F hθ.1 hk.1).symm
  refine ⟨hj,(integral_integral_swap hj).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact reading_mass F hθ.1 (hn θ hθ).1

end UniqueCFT.Selection.Sector
end
