module

public import UniqueCFT.Entropy.Inner.Saturation.Tails
public import UniqueCFT.Entropy.Inner.Saturation.Conserve
import Mathlib.Tactic.Ring

/-! Equality in the masked budget. At every fixed length the two halves
of the dyadic series split the whole slope. Saturating the total mean
therefore determines each half in L¹, and the finite-arm defect then
recovers unequal lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {D : X → ℝ → ℝ → ℝ≥0∞} {d : ℕ → X → ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    {a b g : ℝ}

/-- The limiting contact is constant in the integration variable, up
to null sets allowed to depend on the chosen pair of lengths. -/
def FixedContact (μ : Measure X) (D : X → ℝ → ℝ → ℝ≥0∞) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b, 0 < a → 0 < b → ∀ᵐ x ∂μ, D x a b = ENNReal.ofReal (q a b)

/-- Full L¹ convergence of each of the three retained readings. -/
structure Saturated (μ : Measure X) (d : ℕ → X → ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  slope : Tendsto (fun j => ∫ x, |armSlope (d j x) - armSlope q| ∂μ) atTop (𝓝 0)
  excess : ∀ a, 0 < a →
    Tendsto (fun j => ∫ x, |armLimit (d j x) a - armLimit q a| ∂μ) atTop (𝓝 0)
  contact : ∀ a b, 0 < a → 0 < b →
    Tendsto (fun j => ∫ x, |d j x a b - q a b| ∂μ) atTop (𝓝 0)

namespace LowerContact

variable (h : LowerContact μ D d) (hd : ∀ j, ArmFamily (d j))
    (hi : ∀ j, Integrable (fun x => armSlope (d j x)) μ)
    (hq : ArmLaw q g) (he : FixedContact μ D q)
    (ht : Tendsto (fun j => ∫ x, armSlope (d j x) ∂μ) atTop (𝓝 (armSlope q)))

include h hd hi hq he ht

theorem tail_convergence (ha : 0 < a) :
    Tendsto (fun j => ∫ x, |armSecant (d j x) a - armSecant q a| +
      |(armSlope (d j x) - armSecant (d j x) a) - (armSlope q - armSecant q a)| ∂μ)
      atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,hφ,hx⟩ := (h.comp hψ).extract_tails (fun j => hd (ψ j)) hq he ha
  let u (j : ℕ) := ψ (φ j)
  have hi' (j) := (hd (u j)).integrable_secant (hi (u j)) ha
  refine ⟨φ,?_⟩
  apply conserve (f := fun j x => armSecant (d (u j) x) a)
    (g := fun j x => armSlope (d (u j) x) - armSecant (d (u j) x) a)
    hi' (fun j => (hi (u j)).sub (hi' j))
    (fun j x => div_nonneg (((hd (u j)).law x).limit_nonneg ha.le) ha.le)
    (fun j x => sub_nonneg.mpr (((hd (u j)).law x).ratio_le_slope ha))
    (div_nonneg (hq.limit_nonneg ha.le) ha.le) (sub_nonneg.mpr (hq.ratio_le_slope ha)) hx
  simp only [add_sub_cancel]
  exact ht.comp (hψ.comp hφ.tendsto_atTop)

theorem slope_convergence :
    Tendsto (fun j => ∫ x, |armSlope (d j x) - armSlope q| ∂μ) atTop (𝓝 0) := by
  have hi' (j) := (hd j).integrable_secant (hi j) zero_lt_one
  have ht' := conserve_total (f := fun j x => armSecant (d j x) 1)
    (g := fun j x => armSlope (d j x) - armSecant (d j x) 1)
    hi' (fun j => (hi j).sub (hi' j)) (h.tail_convergence hd hi hq he ht zero_lt_one)
  simpa only [add_sub_cancel] using ht'

theorem secant_convergence (ha : 0 < a) :
    Tendsto (fun j => ∫ x, |armSecant (d j x) a - armSecant q a| ∂μ) atTop (𝓝 0) := by
  have hi' (j) := (hd j).integrable_secant (hi j) ha
  exact conserve_part (f := fun j x => armSecant (d j x) a)
    (g := fun j x => armSlope (d j x) - armSecant (d j x) a)
    hi' (fun j => (hi j).sub (hi' j)) (h.tail_convergence hd hi hq he ht ha)

theorem excess_convergence (ha : 0 < a) :
    Tendsto (fun j => ∫ x, |armLimit (d j x) a - armLimit q a| ∂μ) atTop (𝓝 0) := by
  have hu := (h.secant_convergence hd hi hq he ht ha).const_mul a
  rw [mul_zero] at hu
  refine hu.congr fun j => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [armSecant,armSecant,← sub_div,abs_div,abs_of_pos ha,mul_div_cancel₀ _ ha.ne']

theorem contact_convergence (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun j => ∫ x, |d j x a b - q a b| ∂μ) atTop (𝓝 0) := by
  let F (u : ℝ) (j : ℕ) (x : X) := |armLimit (d j x) u - armLimit q u|
  have hfi {u : ℝ} (hu : 0 < u) (j : ℕ) : Integrable (F u j) μ :=
    (((hd j).integrable_limit (hi j) hu).sub (integrable_const _)).abs
  have hl {u : ℝ} (hu : 0 < u) :
      Tendsto (fun j => ∫ x, F u j x ∂μ) atTop (𝓝 0) :=
    h.excess_convergence hd hi hq he ht hu
  have hsum := ((hl ha).add (hl hb)).add (hl (add_pos ha hb))
  rw [add_zero,add_zero] at hsum
  refine squeeze_zero (fun j => integral_nonneg fun x => abs_nonneg _) ?_ hsum
  intro j
  have hab : Integrable (fun x => F a j x + F b j x) μ := (hfi ha j).add (hfi hb j)
  rw [← integral_add (hfi ha j) (hfi hb j),← integral_add hab (hfi (add_pos ha hb) j)]
  apply integral_mono (((hd j).integrable_contact (hi j) ha hb).sub (integrable_const _)).abs
    (hab.add (hfi (add_pos ha hb) j))
  intro x
  simp only [Pi.sub_apply,Pi.add_apply,F,((hd j).law x).defect ha.le hb.le,hq.defect ha.le hb.le]
  rw [show armLimit (d j x) a + armLimit (d j x) b - armLimit (d j x) (a+b) -
      (armLimit q a + armLimit q b - armLimit q (a+b)) =
      (armLimit (d j x) a - armLimit q a) + (armLimit (d j x) b - armLimit q b) -
        (armLimit (d j x) (a+b) - armLimit q (a+b)) by ring]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem saturated : Saturated μ d q :=
  ⟨h.slope_convergence hd hi hq he ht,fun _ => h.excess_convergence hd hi hq he ht,
    fun _ _ => h.contact_convergence hd hi hq he ht⟩

end LowerContact
end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
