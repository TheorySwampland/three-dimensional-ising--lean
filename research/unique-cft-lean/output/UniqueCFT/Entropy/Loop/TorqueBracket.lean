module

public import UniqueCFT.Entropy.Loop.TorquePanel
import Mathlib.Tactic.Linarith

/-! The same panel bounds both one-sided and symmetric information
charges. The actual conditioning regions may be unbounded and may
depend on the root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ}

theorem TwoSided.inside_opposite (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hb : MeasurableSet B) (z : ℂ) :
    0 ≤ inside S B z + inside S Bᶜ z := by
  rw [inside,inside,←integral_add (integrable_lower hm hb z) (integrable_lower hm hb.compl z)]
  apply integral_nonneg
  intro a
  let X := condition B z a
  change 0 ≤ lower S X + lower S Xᶜ
  refine ge_of_tendsto ((tendsto_lower hs hm X).add (tendsto_lower hs hm Xᶜ)) ?_
  refine Eventually.of_forall fun W => Half.weak_zero hs hm he
    (observed_ne _ _) (observed_ne _ _) ?_
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (mem_observed _ _ _).mp hj |>.2 ((mem_observed _ _ _).mp hi).2

theorem TwoSided.pressure_le_inside (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hb : MeasurableSet B) (z : ℂ) :
    pressure S B z ≤ inside S B z := by
  rw [pressure_inside hm hb]
  linarith only [inside_opposite hs hm he hb z]

namespace Panel

variable {V E : Set ℂ} {t : ℂ → ℝ} {K L : ℝ}

def pair (S : Finset Site → ℝ) (A V E : Set ℂ) (t : ℂ → ℝ) (z : ℂ) :=
  Repair.pressure S (history A (V \ A) t z) z +
    Repair.pressure S (history A (E \ V) (-t) z) z

theorem integrable_repair_history (hm : SiteBound S M) (ha : Window A)
    (hb : Window B) (ht : Measurable t) :
    IntegrableOn (fun z => Repair.pressure S (history A B t z) z) A := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  exact Integrable.of_bound (measurable_pressure_field S (window_history ha hb ht)
    (measurable_history ha.measurable hb.measurable ht)).aestronglyMeasurable M
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Repair.pressure_bound hm _ _)

theorem Frame.integrable_pair (g : Frame K L A V E) (hm : SiteBound S M)
    (ht : Measurable t) : IntegrableOn (pair S A V E t) A :=
  (integrable_repair_history hm g.active (g.region.sdiff g.active) ht).add
    (integrable_repair_history hm g.active (g.outer.sdiff g.region) ht.neg)

theorem Frame.integral_pair (g : Frame K L A V E) (hs : Submodular S)
    (ht : TranslationInvariant S) (hm : SiteBound S M) (hf : Measurable t) (hu : Untied A t) :
    (∫ z in A, pair S A V E t z) = price S A V E := by
  have hv := g.nested
  have he := g.thick
  have hd : Disjoint A (E \ V) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 (hv h)
  have h₁ : V \ A ∪ A = V := sdiff_union_of_subset hv
  have h₂ : E \ V ∪ A = E \ (V \ A) := by
    ext z
    have := @hv z
    have := @he z
    simp only [mem_union,Set.mem_sdiff]
    grind
  unfold pair
  rw [integral_add (integrable_repair_history hm g.active (g.region.sdiff g.active) hf)
    (integrable_repair_history hm g.active (g.outer.sdiff g.region) hf.neg),
    ←bounded_sweep hs ht hm g.active (g.region.sdiff g.active) disjoint_sdiff_right hf hu,
    ←bounded_sweep hs ht hm g.active (g.outer.sdiff g.region) hd hf.neg hu.neg,h₁,h₂]
  rfl

def Sandwiched (A V E : Set ℂ) (t : ℂ → ℝ) (z : ℂ) (B D : Set ℂ) : Prop :=
  history A (V \ A) t z ⊆ B ∧ history A (E \ V) (-t) z ⊆ Dᶜ

theorem Frame.inside_pair (g : Frame K L A V E) (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ht : Measurable t) {z : ℂ} {D : Set ℂ}
    (hb : MeasurableSet B) (hd : MeasurableSet D) (hp : Sandwiched A V E t z B D) :
    inside S B z - inside S D z ≤ pair S A V E t z := by
  have h₁ := window_history g.active (g.region.sdiff g.active) ht z
  have h₂ := window_history g.active (g.outer.sdiff g.region) ht.neg z
  rw [pair,←inside_finite hs hm h₁,←inside_finite hs hm h₂]
  linarith only [inside_antitone hs hm h₁.measurable hb hp.1 z,
    inside_antitone hs hm h₂.measurable hd.compl hp.2 z,inside_opposite hs hm he hd z]

theorem Frame.pressure_pair (g : Frame K L A V E) (hs : Submodular S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (ht : Measurable t) {z : ℂ} {D : Set ℂ}
    (hb : MeasurableSet B) (hd : MeasurableSet D) (hp : Sandwiched A V E t z B D) :
    pressure S B z - pressure S D z ≤ pair S A V E t z := by
  have h₁ := window_history g.active (g.region.sdiff g.active) ht z
  have h₂ := window_history g.active (g.outer.sdiff g.region) ht.neg z
  rw [pair,←finite_pressure hs hm he h₁,←finite_pressure hs hm he h₂,
    sub_eq_add_neg,←pressure_compl]
  exact add_le_add (pressure_antitone hs hm h₁.measurable hb hp.1 z)
    (pressure_antitone hs hm h₂.measurable hd.compl hp.2 z)

end Panel
end UniqueCFT.Entropy.Sweep
end
