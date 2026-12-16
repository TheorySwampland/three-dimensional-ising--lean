module

public import UniqueCFT.Entropy.Planar.Split.WeightDensity
import Mathlib.Tactic.Positivity

/-!
# Correcting one event of the inner record

A null cell is assigned the same strictly positive lower bound.
Thus the correction remains bounded in both directions without a
positivity assumption on each individual atom.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open MeasureTheory Filter Set

variable {α : Type*} {E F Z m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {q v w : α → ℝ} {l r : ℝ} {s t : Set α}

def upperBound (l r : ℝ) := max (1/l) (1/r)

structure Admissible (μ : Measure α) (m : MeasurableSpace α) (l r : ℝ) (w : α → ℝ) : Prop where
  visible : AEStronglyMeasurable[m] w μ
  interval : ∀ᵐ x ∂μ, 1/r ≤ w x ∧ w x ≤ upperBound l r

def Balanced (μ : Measure α) (Z : MeasurableSpace α) (q w : α → ℝ) (s : Set α) : Prop :=
  ∀ t, MeasurableSet[Z] t →
    (∫ x in t ∩ s, w x * q x ∂μ) = μ.real s * μ.real t

theorem Admissible.record (hw : Admissible μ m l r w) (hr : 0 < r) :
    RecordBound μ m w := by
  refine ⟨hw.visible, upperBound l r, ?_⟩
  filter_upwards [hw.interval] with x hx
  rw [abs_of_nonneg ((one_div_pos.mpr hr).le.trans hx.1)]
  exact hx.2

theorem Admissible.mono (hw : Admissible μ E l r w) (hm : E ≤ m) :
    Admissible μ m l r w := ⟨hw.visible.mono hm,hw.interval⟩

theorem CellLaw.join_le (p : CellLaw μ E F Z q l r) : E ⊔ F ≤ m₀ :=
  sup_le p.left (p.ring.trans p.right)

theorem divide_cell {a : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hr : 0 < r)
    (hm : AEStronglyMeasurable[F] v μ)
    (hd : ∀ᵐ x ∂μ, l*a ≤ v x ∧ v x ≤ r*a) :
    ∃ w, Admissible μ F l r w ∧ w * v =ᵐ[μ] (fun _ => a) := by
  rcases ha.eq_or_lt with he | ha'
  · subst a
    refine ⟨fun _ => 1/r, ⟨aestronglyMeasurable_const,.of_forall fun _ =>
      ⟨le_rfl,le_max_right _ _⟩⟩,?_⟩
    filter_upwards [hd] with x hx
    simp only [mul_zero] at hx
    rw [Pi.mul_apply, le_antisymm hx.2 hx.1, mul_zero]
  refine ⟨(fun _ => a) / v, ⟨aestronglyMeasurable_const.div₀ hm, ?_⟩,?_⟩
  · filter_upwards [hd] with x hx
    have hv := (mul_pos hl ha').trans_le hx.1
    rw [Pi.div_apply]
    constructor
    · rw [div_le_div_iff₀ hr hv, one_mul, mul_comm a]
      exact hx.2
    apply le_trans _ (le_max_left _ _)
    rw [div_le_div_iff₀ hv hl, one_mul, mul_comm a]
    exact hx.1
  filter_upwards [hd] with x hx
  rw [Pi.mul_apply, Pi.div_apply, div_mul_cancel₀ _ ((mul_pos hl ha').trans_le hx.1).ne']

variable [IsProbabilityMeasure μ]

theorem CellLaw.single (p : CellLaw μ E F Z q l r) (hs : MeasurableSet[E] s) :
    ∃ w, Admissible μ (E ⊔ F) l r w ∧ Balanced μ Z q w s := by
  obtain ⟨w,hw,h⟩ := divide_cell measureReal_nonneg p.lower p.upper
    (p.visible s hs) (p.bounds s hs)
  refine ⟨w,hw.mono le_sup_right,?_⟩
  intro t ht
  have hs' := p.left _ hs
  have hi := p.weight.indicator hs'
  have hh := ((hw.record p.upper).mono p.ring).mono p.right
  have hb := (hh.mul hi).integrable le_rfl
  have he := (condExp_mul_of_aestronglyMeasurable_left (hw.visible.mono p.ring)
    hb (hi.integrable le_rfl)).trans h
  have hx : s.indicator (w*q) = w * s.indicator q := by
    funext x
    by_cases hxs : x ∈ s <;> simp [hxs]
  change (∫ x in t ∩ s, (w*q) x ∂μ) = _
  rw [← setIntegral_indicator hs', hx, ← setIntegral_condExp p.right hb ht,
    integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, smul_eq_mul, mul_comm]

end UniqueCFT.Entropy.Planar.SplitWeight
end
