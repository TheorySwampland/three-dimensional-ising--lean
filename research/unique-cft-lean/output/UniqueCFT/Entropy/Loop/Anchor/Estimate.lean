module

public import UniqueCFT.Entropy.Loop.Anchor.Order
public import UniqueCFT.Entropy.Repair.Reverse
import Mathlib.Tactic.Linarith

/-! At every swept point compare two arbitrary conditioning sets,
possibly unbounded. The sum of the two finite history pressures is a
single nonnegative majorant; its area integral is the exact exchange. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open MeasureTheory Set Filter

variable {ι : Type*} [LinearOrder ι] {S : Finset Site → ℝ} {M : ℝ}
    {A B D K J : Set ℂ} {z : ℂ} {f : ℂ → ℝ}

namespace Order
variable (o : Order ι)

def loss (S : Finset Site → ℝ) (A B D : Set ℂ) (z : ℂ) :=
  TwoSided.pressure S (o.history A B z) z +
  TwoSided.pressure S (o.reverse.history A D z) z

theorem measurable_loss (S : Finset Site → ℝ) (ha : Window A) (hb : Window B) (hd : Window D) :
    Measurable (o.loss S A B D) :=
  (TwoSided.measurable_pressure S (o.measurable_history ha hb) measurable_id).add
    (TwoSided.measurable_pressure S (o.reverse.measurable_history ha hd) measurable_id)

theorem integrable_history (hm : SiteBound S M) (ha : Window A) (hb : Window B) :
    IntegrableOn (fun z => TwoSided.pressure S (o.history A B z) z) A := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  exact Integrable.of_bound
    (TwoSided.measurable_pressure S (o.measurable_history ha hb) measurable_id).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact TwoSided.pressure_bound hm _ _)

theorem integrable_loss (hm : SiteBound S M) (ha : Window A) (hb : Window B) (hd : Window D) :
    IntegrableOn (o.loss S A B D) A :=
  (o.integrable_history hm ha hb).add (o.reverse.integrable_history hm ha hd)

theorem loss_integral (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ha : Window A) (hb : Window B) (hd : Window D)
    (hab : Disjoint A B) (had : Disjoint A D) :
    (∫ z in A, o.loss S A B D z) = exchange S A B D := by
  unfold loss exchange
  rw [integral_add (o.integrable_history hm ha hb) (o.reverse.integrable_history hm ha hd),
    o.integral hs ht hm he ha hb hab, o.reverse.integral hs ht hm he ha hd had]

theorem loss_nonneg (hs : Submodular S) (hm : SiteBound S M)
    (ha : Window A) (hb : Window B) (hd : Window D)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D) (z : ℂ) :
    0 ≤ o.loss S A B D z := by
  have hu : o.history A B z ⊆ (o.reverse.history A D z)ᶜ := by
    rintro w (h₁|h₁) (h₂|h₂)
    · exact disjoint_left.mp hbd h₁ h₂
    · exact disjoint_left.mp hab h₂.1 h₁
    · exact disjoint_left.mp had h₁.1 h₂
    exact h₁.2.not_ge h₂.2.le
  have h := TwoSided.pressure_antitone hs hm (o.window ha hb z).measurable
    (o.reverse.window ha hd z).measurable.compl hu z
  rw [TwoSided.pressure_compl] at h
  exact neg_le_iff_add_nonneg.mp h

end Order

/-- Inclusion of earlier sites for the forward sweep and later sites
for the backward sweep. Equal times can be ignored at a root for
which all ties are null under the orientation average. -/
structure Fits (A B D K : Set ℂ) (f : ℂ → ℝ) (z : ℂ) : Prop where
  measurable : MeasurableSet K
  before : B ⊆ K
  after : D ⊆ Kᶜ
  early : ∀ w ∈ A, f w < f z → w ∈ K
  late : ∀ w ∈ A, f z < f w → w ∉ K

def Untied (A : Set ℂ) (f : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → z + rotation a (embed i) ∈ A →
    f (z + rotation a (embed i)) ≠ f z

private theorem score_le (hs : Submodular S) (hm : SiteBound S M)
    {A B : Set Site} (h : ∀ i, i ≠ 0 → i ∈ A → i ∈ B) :
    TwoSided.score S B ≤ TwoSided.score S A := by
  rw [TwoSided.score_congr S (B := A \ {0}) (A := A)
    (fun _ hi => ⟨fun ha => ⟨ha,hi⟩,fun ha => ha.1⟩)]
  exact TwoSided.score_antitone hs hm (fun i hi => h i hi.2 hi.1)

theorem Fits.upper (h : Fits A B D K f z) (hs : Submodular S) (hm : SiteBound S M)
    (ha : Window A) (hb : Window B) (hf : Measurable f) (hu : Untied A f z) :
    TwoSided.pressure S K z ≤ TwoSided.pressure S ((byTime f hf).history A B z) z := by
  apply integral_mono_ae (TwoSided.integrable_score hm h.measurable z)
    (TwoSided.integrable_score hm ((byTime f hf).window ha hb z).measurable z)
  filter_upwards [hu] with a hu
  apply score_le hs hm
  rintro i hi (hx|hx)
  · exact h.before hx
  exact h.early _ hx.1 ((key_lt.mp hx.2).resolve_right fun he => hu i hi hx.1 he.1)

theorem Fits.lower (h : Fits A B D K f z) (hs : Submodular S) (hm : SiteBound S M)
    (ha : Window A) (hd : Window D) (hf : Measurable f) (hu : Untied A f z) :
    -TwoSided.pressure S K z ≤ TwoSided.pressure S ((byTime f hf).reverse.history A D z) z := by
  rw [← TwoSided.pressure_compl]
  apply integral_mono_ae (TwoSided.integrable_score hm h.measurable.compl z)
    (TwoSided.integrable_score hm ((byTime f hf).reverse.window ha hd z).measurable z)
  filter_upwards [hu] with a hu
  apply score_le hs hm
  rintro i hi (hx|hx)
  · exact h.after hx
  exact h.late _ hx.1 ((key_lt.mp hx.2).resolve_right fun he => hu i hi hx.1 he.1.symm)

theorem Fits.bound (h : Fits A B D K f z) (k : Fits A B D J f z)
    (hs : Submodular S) (hm : SiteBound S M) (ha : Window A) (hb : Window B) (hd : Window D)
    (hf : Measurable f) (hu : Untied A f z) :
    |TwoSided.pressure S K z - TwoSided.pressure S J z| ≤
      (byTime f hf).loss S A B D z := by
  rw [abs_sub_le_iff,Order.loss]
  constructor
  · rw [sub_eq_add_neg]
    exact add_le_add (h.upper hs hm ha hb hf hu) (k.lower hs hm ha hd hf hu)
  rw [sub_eq_add_neg]
  exact add_le_add (k.upper hs hm ha hb hf hu) (h.lower hs hm ha hd hf hu)

end UniqueCFT.Entropy.Sweep.Anchor
end
