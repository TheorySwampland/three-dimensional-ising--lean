module

public import UniqueCFT.Entropy.Inner.Saturation.Exhaustion

/-! Bounded real tests of an extended contact value, including the
case of infinite mutual information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter Set
open scoped Topology ENNReal

def clip (M : ℝ) (x : ℝ≥0∞) : ℝ := (min x (ENNReal.ofReal M)).toReal

theorem clip_nonneg (M : ℝ) (x : ℝ≥0∞) : 0 ≤ clip M x := ENNReal.toReal_nonneg

theorem ofReal_clip (M : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (clip M x) = min x (ENNReal.ofReal M) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))

theorem clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ≥0∞) : clip M x ≤ M :=
  (ENNReal.ofReal_le_ofReal_iff hM).mp ((ofReal_clip M x).trans_le (min_le_right _ _))

theorem lt_of_lt_clip {x : ℝ≥0∞} {M y : ℝ} (h : y < clip M x) (hy : 0 ≤ y) :
    ENNReal.ofReal y < x :=
  ((ENNReal.ofReal_lt_ofReal_iff (hy.trans_lt h)).mpr h).trans_le
    ((ofReal_clip M x).trans_le (min_le_left _ _))

theorem clip_ofReal {M x : ℝ} (hx : 0 ≤ x) (hle : x ≤ M) :
    clip M (ENNReal.ofReal x) = x := by
  rw [clip,min_eq_left (ENNReal.ofReal_le_ofReal hle),ENNReal.toReal_ofReal hx]

theorem integrable_clip {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {T : X → ℝ≥0∞} (ht : AEMeasurable T ρ) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun x => clip M (T x)) ρ := by
  apply (integrable_const M).mono'
    ((ht.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact clip_le hM _

variable {ι : Type*} {P : ι → Set ℂ} {S : Finset Site → ℝ} {N : ℕ → ℝ}
    {a b : ℝ} {ρ : Measure ℝ} {T : ℝ → ℝ≥0∞}

/-- Interior approximation by the same countable family, without
assuming finiteness of the limiting contact. -/
def Detects (ρ : Measure ℝ) (S : Finset Site → ℝ) (N : ℕ → ℝ)
    (a b : ℝ) (P : ι → Set ℂ) (T : ℝ → ℝ≥0∞) : Prop :=
  ∀ᵐ r ∂ρ, ∀ y, 0 < y → ENNReal.ofReal y < T r →
    ∃ i, closure (P i) ⊆ leftArm r (b*r) ∧ ∀ᶠ j in atTop, y < probeGain S N a (P i) j r

theorem Detects.interior (h : Detects ρ S N a b P T) (M : ℝ) :
    InteriorLower ρ S N a b P (fun r => clip M (T r)) := by
  filter_upwards [h] with r hr
  exact fun y hy hyt => hr y hy (lt_of_lt_clip hyt hy.le)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
