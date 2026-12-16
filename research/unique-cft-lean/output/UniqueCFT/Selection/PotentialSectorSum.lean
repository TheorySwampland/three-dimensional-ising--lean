module

public import UniqueCFT.Selection.PotentialSectorSlice
import Mathlib.Tactic.Linarith

/-! A bound on the error in each angular sector yields a bound on
the full initial arc. The coefficient of the unshifted comparison
profile is exactly one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Sector

open MeasureTheory Real Set Filter

variable {T : ℝ} {A F : ℝ → ℝ} {E : ℝ → ℝ → ℝ}

def error (T : ℝ) (E : ℝ → ℝ → ℝ) (b : ℝ) :=
  2 / b * ∫ θ in core T b, E b θ

theorem growth_integrable (hT : T ≤ 1) (hf : Measurable F)
    (hfi : IntegrableOn F (Ioc 0 T)) (hfn : ∀ θ ∈ Ioc 0 T, 0 ≤ F θ) :
    IntegrableOn (fun θ => growth θ * F θ) (Ioc 0 T) := by
  apply hfi.mono_nonneg (growth_measurable.mul hf).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg (growth_nonneg hθ.1.le) (hfn θ hθ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_le_of_le_one_left (hfn θ hθ) (growth_le_one ⟨hθ.1,hθ.2.trans hT⟩)

theorem sum (hT : T ≤ 1)
    (ha : Measurable A) (hai : IntegrableOn A (Ioc 0 T)) (han : ∀ θ ∈ Ioc 0 T, 0 ≤ A θ)
    (hf : Measurable F) (hfi : IntegrableOn F (Ioc 0 T)) (hfn : ∀ θ ∈ Ioc 0 T, 0 ≤ F θ)
    (he : ∀ b ∈ Ioc 0 T, IntegrableOn (E b) (core T b))
    (hi : IntegrableOn (error T E) (Ioc 0 T))
    (h : ∀ b ∈ Ioc 0 T, ∀ θ ∈ core T b, 2 / θ * A θ ≤
      2 / b * E b θ + reading growth F b (θ-shift b)) :
    (∫ θ in Ioc 0 T, A θ) ≤ (∫ b in Ioc 0 T, error T E b) +
      (∫ θ in Ioc 0 T, F θ) + ∫ θ in Ioc 0 T, growth θ * F θ := by
  have hg := growth_integrable hT hf hfi hfn
  obtain ⟨hi₁,he₁⟩ := reading_fubini (g := 0) measurable_const ha
    (fun θ hθ => ⟨le_rfl,han θ hθ⟩) (by simpa using hai)
  obtain ⟨hi₂,he₂⟩ := reading_fubini growth_measurable hf
    (fun θ hθ => ⟨growth_nonneg hθ.1.le,hfn θ hθ⟩) (by
      simp only [add_mul,one_mul]; exact hfi.add hg)
  simp only [Pi.zero_apply,add_zero,one_mul] at he₁
  simp only [add_mul,one_mul] at he₂
  rw [integral_add hfi hg] at he₂
  rw [←he₁, ←initial_outer, add_assoc, ←he₂]
  have ht : (∫ b in Ioc 0 T, ∫ θ in Ioc 0 T, reading growth F b θ) ≤
      ∫ b, ∫ θ in Ioc 0 T, reading growth F b θ := by
    apply setIntegral_le_integral hi₂.integral_prod_left
    refine .of_forall fun b => integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact reading_nonneg growth b hθ.1 (hfn θ hθ)
  refine le_trans ?_ (add_le_add_right ht _)
  have hi' : IntegrableOn (fun b => ∫ θ in Ioc 0 T, reading growth F b θ) (Ioc 0 T) :=
    hi₂.integral_prod_left.integrableOn
  rw [← integral_add hi hi']
  apply integral_mono_ae hi₁.integral_prod_left.integrableOn (hi.add hi')
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hi₁.prod_right_ae,
    ae_restrict_of_ae hi₂.prod_right_ae] with b hb hb₁ hb₂
  exact compare_slice hT hb hb₁ hb₂ hfn (he b hb) (h b hb)

end UniqueCFT.Selection.Sector
end
