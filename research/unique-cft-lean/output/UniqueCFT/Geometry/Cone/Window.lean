module

public import UniqueCFT.Geometry.Cone.Height
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Subtract the shortest diamond to eliminate the cutoff-dependent
intercept. The remaining mass is on an open lower boundary. This proves
all needed monotonicity and one-sided continuity from the representation
itself, with no assumption excluding mass on a curved boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Filter Set
open scoped Topology

/-- Gain over the shortest vertical reading when the upper vertex moves. -/
def window (t : ℝ) (Q : ℝ → ℝ) :=
  {w : ℝ × ℝ | Q w.1 < w.2 ∧ w.2 ≤ vertical t w.1}

variable {ν : Measure (ℝ × ℝ)} {t ε : ℝ} {H : ℝ → ℝ → ℝ} {L : ℝ → ℝ}

theorem window_anti {Q R : ℝ → ℝ} (t : ℝ) (h : ∀ y, Q y ≤ R y) :
    window t R ⊆ window t Q :=
  fun w hw => ⟨(h w.1).trans_lt hw.1, hw.2⟩

private theorem window_of_strip {c : ℝ} {Q : ℝ → ℝ}
    (hfin : ν (strip c (vertical t)) ≠ ⊤) (hm : Measurable Q)
    (hlo : ∀ y, c ≤ Q y) (hhi : ∀ y, Q y ≤ vertical t y) :
    ν (window t Q) ≠ ⊤ ∧ ν.real (window t Q) =
      ν.real (strip c (vertical t)) - ν.real (strip c Q) := by
  have hsub : strip c Q ⊆ strip c (vertical t) :=
    fun w hw => ⟨hw.1, hw.2.trans (hhi w.1)⟩
  have hmeas : MeasurableSet (strip c Q) :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hm.comp measurable_fst))
  have he : window t Q = strip c (vertical t) \ strip c Q := by
    ext w
    exact ⟨fun h => ⟨⟨(hlo _).trans_lt h.1, h.2⟩, fun h' => h.1.not_ge h'.2⟩,
      fun h => ⟨lt_of_not_ge fun h' => h.2 ⟨h.1.1, h'⟩, h.1.2⟩⟩
  rw [he]
  exact ⟨measure_ne_top_of_subset sdiff_subset hfin, measureReal_sdiff hsub hmeas hfin⟩

theorem vertical_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : ℝ) :
    vertical b y ≤ vertical a y := div_le_div_of_nonneg_left (by positivity) ha hab

/-- The gain in a tilted direction is a finite mass independent of the
chosen baseline. -/
theorem HeightReading.tilt_gain {F : ℝ → ℝ} (h : HeightReading ν ε t F L)
    (ht : 0 < t) (hε : ε ∈ Ioc (0 : ℝ) 1) (θ : ℝ) :
    ν (window t (tilted ε t θ)) ≠ ⊤ ∧
      F θ = L t + ν.real (window t (tilted ε t θ)) := by
  obtain ⟨c, b, _, hc, hfin, hf, hl⟩ := h
  have hw := window_of_strip (Q := tilted ε t θ) hfin (by unfold tilted; fun_prop)
    (by
      intro y
      rw [tilted_eq ht]
      have h₁ := (cut_mem hε.2 (θ - phase y)).1
      exact hc.le.trans ((div_le_div_of_nonneg_right h₁ ht.le).trans
        (le_mul_of_one_le_right (div_nonneg (hε.1.le.trans h₁) ht.le) (le_add_of_nonneg_right (sq_nonneg y))))
    ) (by
      intro y
      rw [tilted_eq ht, vertical, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (cut_mem hε.2 _).2) ht.le)
  refine ⟨hw.1, ?_⟩
  rw [hf, hl t ⟨le_rfl, (le_div_iff₀ hε.1).mpr (mul_le_of_le_one_right ht.le hε.2)⟩, hw.2]
  ring

/-- Existence of the height representation at all positive cutoffs. -/
def AllHeights (ν : Measure (ℝ × ℝ)) (t : ℝ) (H : ℝ → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ ε ∈ Ioc (0 : ℝ) 1, HeightReading ν ε t (H ε) L

theorem AllHeights.tilt_antitone (h : AllHeights ν t H L) (ht : 0 < t) (θ : ℝ) :
    AntitoneOn (fun ε => H ε θ) (Ioc 0 1) := by
  intro e he f hf hef
  obtain ⟨hfin, heq⟩ := (h e he).tilt_gain ht he θ
  change H f θ ≤ H e θ
  rw [(h f hf).tilt_gain ht hf θ |>.2, heq]
  exact add_le_add_right (measureReal_mono (window_anti _ fun y => by
    rw [tilted_eq ht, tilted_eq ht]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (cut_mono _ hef) ht.le) (by positivity)) hfin) _

theorem AllHeights.vertical_gain (h : AllHeights ν t H L) (ht : 0 < t)
    {a : ℝ} (ha : t ≤ a) :
    ν (window t (vertical a)) ≠ ⊤ ∧ L a = L t + ν.real (window t (vertical a)) := by
  have hp := ht.trans_le ha
  have he : t / a ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht hp, (div_le_one hp).mpr ha⟩
  obtain ⟨c, b, _, hc, hfin, _, hl⟩ := h (t / a) he
  have hw := window_of_strip (Q := vertical a) hfin (by unfold vertical; fun_prop)
    (by
      intro y
      rw [show t / a / t = 1 / a by field_simp] at hc
      exact hc.le.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg y)) hp.le))
    (vertical_anti ht ha)
  have hx : t / (t / a) = a := by field_simp
  refine ⟨hw.1, ?_⟩
  rw [hx] at hl
  rw [hl a ⟨ha, le_rfl⟩, hl t ⟨le_rfl, ha⟩, hw.2]
  ring

theorem AllHeights.vertical_monotone (h : AllHeights ν t H L) (ht : 0 < t) :
    MonotoneOn L (Ici t) := by
  intro u hu v hv huv
  obtain ⟨hfin, hv'⟩ := h.vertical_gain ht hv
  rw [(h.vertical_gain ht hu).2, hv']
  exact add_le_add_right (measureReal_mono
    (window_anti _ (vertical_anti (ht.trans_le hu) huv)) hfin) _

end UniqueCFT.Geometry.Cone
end
