module

public import UniqueCFT.Analysis.Abel.Residual
public import UniqueCFT.Analysis.Abel.Monotone
import Mathlib.Tactic.Positivity

/-! Inversion on long intervals. The threshold can be zero. The conclusion
identifies the signal at every permitted distance, with no continuity
assumption on the monotone input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set

/-- A monotone arcsine average with a linear, constant and reciprocal term
has no linear term. The signal doubles the reciprocal coefficient. -/
theorem invert {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {l : ℝ → ℝ} (hm : MonotoneOn l (Ioi t₀))
    {a b c : ℝ} (h : ∀ t > t₀,
      IntegrableOn (fun x => l (t / x) / (Real.pi * Real.sqrt (x * (1 - x)))) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, l (t / x) / (Real.pi * Real.sqrt (x * (1 - x)))) =
        a * t + b + c / t) :
    a = 0 ∧ ∀ t > t₀, l t = b + 2 * c / t := by
  let D := {u : ℝ | 0 < u ∧ t₀ * u < 1}
  have hd : D ⊆ Ioi 0 := fun _ hu => hu.1
  have hD : IsOpen D :=
    isOpen_Ioi.inter (isOpen_lt (continuous_const.mul continuous_id') continuous_const)
  have hi {u : ℝ} (hu : u ∈ D) : t₀ < 1 / u := (lt_div_iff₀ hu.1).mpr hu.2
  have hr {t : ℝ} (ht : t₀ < t) : 1 / t ∈ D := by
    have ht' := ht₀.trans_lt ht
    refine ⟨one_div_pos.mpr ht', ?_⟩
    rw [← div_eq_mul_one_div]
    exact (div_lt_one ht').mpr ht
  have hp (s : ℝ) (hs : s ∈ D) := residual_primitive
    (t₀ := t₀) (l := l) (a := a) (b := b) (c := c) h hs.1 (hi hs)
  have hf : AntitoneOn (fun u => l (1 / u)) D :=
    fun _ hu _ hv huv => hm (hi hv) (hi hu) (one_div_le_one_div_of_le hu.1 huv)
  have he : EqOn (fun u => l (1 / u)) (fun u => b + 2 * c * u) D :=
    antitone_eq_of_primitive hD hd hf (by fun_prop) (w := kernel)
      (fun _ hu => kernel_pos hu.1) (fun s hs => (hp s hs).2)
  refine ⟨(hp _ (hr (lt_add_one t₀))).1, ?_⟩
  intro t ht
  simpa only [one_div_one_div, div_eq_mul_one_div (2 * c)] using he (hr ht)

end UniqueCFT.Abel
end
