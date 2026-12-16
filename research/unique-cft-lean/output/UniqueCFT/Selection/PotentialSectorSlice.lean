module

public import UniqueCFT.Selection.PotentialSectorShift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Translation on one angular sector and its exact initial support.
All angular endpoints are immaterial at the level of the Lebesgue
integral, but half-open sectors give exact support identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Sector

open MeasureTheory Real Set Filter

variable {F A E : ℝ → ℝ} {T b θ : ℝ}

theorem core_subset (hb : 0 < b) : core T b ⊆ Ioc 0 T :=
  Ioc_subset_Ioc hb.le (min_le_right _ _)

theorem initial_support (hθ : θ ∈ Ioc 0 T) (he : b ∈ edges 0 θ) :
    b ∈ Ioc 0 T ∧ θ ∈ core T b := by
  have ht : θ / 2 ≤ b := he.1
  have hb : b < θ := by simpa only [Pi.zero_apply,mul_zero,zero_div,add_zero] using he.2
  exact ⟨⟨(half_pos hθ.1).trans_le ht,hb.le.trans hθ.2⟩,
    hb,le_min (by linarith only [ht]) hθ.2⟩

theorem initial_outer (A : ℝ → ℝ) (T : ℝ) :
    (∫ b in Ioc 0 T, ∫ θ in Ioc 0 T, reading 0 A b θ) =
      ∫ b, ∫ θ in Ioc 0 T, reading 0 A b θ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro b hb
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro θ hθ
  exact ite_eq_right (fun he => hb (initial_support hθ he).1)

theorem initial_inner (hb : 0 < b) (A : ℝ → ℝ) (T : ℝ) :
    (∫ θ in Ioc 0 T, reading 0 A b θ) = ∫ θ in core T b, reading 0 A b θ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (core_subset hb)
  intro θ hθ
  exact ite_eq_right (fun he => hθ.2 (initial_support hθ.1 he).2)

theorem translate (hT : T ≤ 1) (hb : b ∈ Ioc 0 T)
    (hi : IntegrableOn F (Ioc 0 T)) (hn : ∀ θ ∈ Ioc 0 T, 0 ≤ F θ) :
    IntegrableOn (fun θ => F (θ - shift b)) (core T b) ∧
      (∫ θ in core T b, F (θ - shift b)) ≤ ∫ θ in Ioc 0 T, F θ := by
  have he : b ≤ min (2*b) T := le_min (by linarith only [hb.1]) hb.2
  obtain ⟨hl,hu⟩ := shift_range ⟨hb.1,hb.2.trans hT⟩
  have hs : Ioc (b-shift b) (min (2*b) T-shift b) ⊆ Ioc 0 T :=
    Ioc_subset_Ioc (by linarith only [hu,hb.1]) ((sub_le_self _ hl).trans (min_le_right _ _))
  have ht := sub_le_sub_right he (shift b)
  have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hi.mono_set hs)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp
    simpa only [sub_add_cancel] using hw.comp_sub_right (shift b)
  · rw [core, ← intervalIntegral.integral_of_le he, intervalIntegral.integral_comp_sub_right,
      intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioc).mono hn)
      (.of_forall fun _ hx => hs hx)

theorem compare_slice (hT : T ≤ 1) (hb : b ∈ Ioc 0 T)
    (ha : IntegrableOn (reading 0 A b) (Ioc 0 T))
    (hf : IntegrableOn (reading growth F b) (Ioc 0 T))
    (hn : ∀ θ ∈ Ioc 0 T, 0 ≤ F θ)
    (he : IntegrableOn E (core T b))
    (h : ∀ θ ∈ core T b, 2 / θ * A θ ≤
      2 / b * E θ + reading growth F b (θ-shift b)) :
    (∫ θ in Ioc 0 T, reading 0 A b θ) ≤ 2 / b * (∫ θ in core T b, E θ) +
      ∫ θ in Ioc 0 T, reading growth F b θ := by
  have hn' : ∀ θ ∈ Ioc 0 T, 0 ≤ reading growth F b θ :=
    fun _ hθ => reading_nonneg growth b hθ.1 (hn _ hθ)
  obtain ⟨hi,hl⟩ := translate hT hb hf hn'
  rw [initial_inner hb.1]
  refine le_trans ?_ (add_le_add_right hl _)
  rw [← integral_const_mul,← integral_add (he.const_mul _) hi]
  apply integral_mono_ae (ha.mono_set (core_subset hb.1)) ((he.const_mul _).add hi)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hd : b ∈ edges 0 θ := by
    have hh := (le_min_iff.mp hθ.2).1
    simp only [edges, Pi.zero_apply, mul_zero, zero_div, add_zero,mem_Ico]
    exact ⟨by linarith only [hh],hθ.1⟩
  rw [reading,ite_eq_left hd]
  exact h θ hθ

end UniqueCFT.Selection.Sector
end
