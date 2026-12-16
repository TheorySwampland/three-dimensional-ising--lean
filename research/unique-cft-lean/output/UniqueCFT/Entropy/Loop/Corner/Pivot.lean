module

public import UniqueCFT.Entropy.SweepSample
public import UniqueCFT.Entropy.Half.Bridge
import Mathlib.Tactic.Linarith

/-! Two fixed endpoints for a sweep of a wedge. A rounded cap in the
middle is allowed. The readout uses only bounded windows, including
the common exterior on the two flanks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Set Bornology

def room (T x : ℝ) := T - |x|

def box (T : ℝ) := {z : ℂ | |z.re| < 6*T ∧ |z.im| < 6*T}

def added (T : ℝ) (b t : ℝ → ℝ) :=
  {z : ℂ | 0 < room T z.re ∧ b z.re ≤ z.im ∧ z.im < t z.re}

def roof (T : ℝ) (t : ℝ → ℝ) :=
  {z : ℂ | z ∈ box T ∧ z.im < t z.re}

def buffer (T : ℝ) (b t : ℝ → ℝ) :=
  {z : ℂ | z ∈ box T ∧ (room T z.re ≤ 0 → t z.re ≤ z.im → b z.re ≤ z.im)}

structure Fits (T : ℝ) (b t : ℝ → ℝ) : Prop where
  inside : ∀ x, 0 < room T x → 0 ≤ b x ∧ 0 ≤ t x ∧ t x ≤ 2 * room T x
  outside : ∀ x, room T x ≤ 0 → room T x ≤ t x ∧ t x ≤ 0

def sample (S : Finset Site → ℝ) (T : ℝ) (b t : ℝ → ℝ) (ω : Circle × ℂ) :=
  Half.gain S (sites ω (added T b t)) (sites ω (roof T t)) (sites ω (buffer T b t))

variable {T : ℝ} {b t : ℝ → ℝ}

theorem measurable_room (T : ℝ) : Measurable (room T) :=
  measurable_const.sub (continuous_id'.abs.measurable)

theorem window_box (T : ℝ) : Window (box T) := by
  refine ⟨(measurableSet_lt Complex.continuous_re.abs.measurable measurable_const).inter
    (measurableSet_lt Complex.continuous_im.abs.measurable measurable_const), ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨12*T, ?_⟩
  rintro z ⟨hx,hy⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem Fits.added_roof (h : Fits T b t) : added T b t ⊆ roof T t := by
  rintro z ⟨hx,hy,hz⟩
  obtain ⟨hp,_,hq⟩ := h.inside z.re hx
  refine ⟨⟨?_,?_⟩,hz⟩
  · unfold room at hx
    linarith only [hx,abs_nonneg z.re]
  · rw [abs_of_nonneg (hp.trans hy)]
    unfold room at hx hq
    linarith only [hx,hz,hq,abs_nonneg z.re]

theorem roof_buffer (T : ℝ) (b t : ℝ → ℝ) : roof T t ⊆ buffer T b t :=
  fun _ h => ⟨h.1,fun _ hn => False.elim (h.2.not_ge hn)⟩

theorem bounded_roof (T : ℝ) (t : ℝ → ℝ) : IsBounded (roof T t) :=
  (window_box T).bounded.subset (fun _ hz => hz.1)

theorem bounded_buffer (T : ℝ) (b t : ℝ → ℝ) : IsBounded (buffer T b t) :=
  (window_box T).bounded.subset (fun _ hz => hz.1)

theorem Fits.window_added (h : Fits T b t) (hb : Measurable b) (ht : Measurable t) :
    Window (added T b t) :=
  ⟨(measurableSet_lt measurable_const ((measurable_room T).comp Complex.measurable_re)).inter
    ((measurableSet_le (hb.comp Complex.measurable_re) Complex.measurable_im).inter
      (measurableSet_lt Complex.measurable_im (ht.comp Complex.measurable_re))),
    (bounded_roof T t).subset h.added_roof⟩

theorem window_roof (T : ℝ) (ht : Measurable t) : Window (roof T t) :=
  ⟨(window_box T).measurable.inter
    (measurableSet_lt Complex.measurable_im (ht.comp Complex.measurable_re)), bounded_roof T t⟩

theorem window_buffer (T : ℝ) (hb : Measurable b) (ht : Measurable t) :
    Window (buffer T b t) := by
  refine ⟨?_,bounded_buffer T b t⟩
  have he : buffer T b t = box T \ {z : ℂ |
      room T z.re ≤ 0 ∧ t z.re ≤ z.im ∧ z.im < b z.re} := by
    ext z
    simp [buffer,not_and]
  rw [he]
  exact (window_box T).measurable.diff
    ((measurableSet_le ((measurable_room T).comp Complex.measurable_re) measurable_const).inter
      ((measurableSet_le (ht.comp Complex.measurable_re) Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im (hb.comp Complex.measurable_re))))

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
