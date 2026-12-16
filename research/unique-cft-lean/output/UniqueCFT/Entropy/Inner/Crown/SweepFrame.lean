module

public import UniqueCFT.Geometry.Crown.Coordinate
public import UniqueCFT.Entropy.Inner.Polygon.Arc
import Mathlib.Tactic.Linarith

/-! Fix the two points of tangency and vary the radius.  The two
unions used for the information comparison are enlarged to their
sides of the common envelope, so there is no measurability issue
with a moving union of polygonal windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric Real
open UniqueCFT.Entropy.Sweep Inner.Polygon UniqueCFT.Geometry.Polygon

variable (g : Layout)

def span (r : ℝ) := 2 * (g.X - r * g.s)

def anchor (r : ℝ) : ℂ := ⟨g.X - r * g.s, -(r * g.c)⟩

def stadium (r : ℝ) := {z | z - g.anchor r ∈ tube r (-(g.span r)) 0}

def body (n : ℕ) (r : ℝ) := {z | z - g.anchor r ∈ rounded n (g.span r) r}

def upperPart (b : ℝ) :=
  (g.envelope \ g.stadium b) ∩ {z | |z.re| ≤ g.X ∧ 0 ≤ z.im}

def outerPart (b : ℝ) :=
  (g.envelope \ g.stadium b) ∩ {z | g.X < |z.re| ∨ z.im < -(4*g.d)}

def history (b r : ℝ) := g.stadium b ∪ (g.upperPart b ∩ g.stadium r)

theorem window_envelope : Window g.envelope := by
  constructor
  · change MeasurableSet ({z : ℂ | ‖z‖ ≤ g.R} ∩ {z | ∀ j, g.above j z < 0 ∧
      (g.d ≤ |g.along j z| → g.above j z ≤ -4*g.δ)})
    refine (measurableSet_le continuous_norm.measurable measurable_const).inter ?_
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    have hm : Measurable (g.offset j) := by
      cases j
      · exact Complex.measurable_re.neg.sub_const _
      · exact Complex.measurable_re.sub_const _
    have hb : Measurable (g.above j) :=
      (hm.const_mul _).add (Complex.measurable_im.const_mul _)
    have hl : Measurable (g.along j) :=
      (hm.const_mul _).sub (Complex.measurable_im.const_mul _)
    rw [ofPred_and]
    refine (measurableSet_lt hb measurable_const).inter ?_
    simp only [imp_iff_not_or,ofPred_or]
    exact (measurableSet_le measurable_const (continuous_abs.measurable.comp hl)).compl.union
      (measurableSet_le hb measurable_const)
  · exact isBounded_iff_forall_norm_le.mpr ⟨g.R, fun _ h => h.1⟩

private theorem window_shift {A : Set ℂ} (h : Window A) (v : ℂ) : Window {z | z-v ∈ A} := by
  refine ⟨h.measurable.preimage (measurable_id.sub measurable_const),?_⟩
  obtain ⟨R,hR⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖v‖, ?_⟩
  intro z hz
  exact (sub_add_cancel z v).symm ▸ (norm_add_le (z-v) v).trans (add_le_add_left (hR _ hz) _)

theorem window_stadium (r : ℝ) : Window (g.stadium r) :=
  window_shift (window_tube _ _ _) _

theorem window_body (n : ℕ) (r : ℝ) : Window (g.body n r) :=
  window_shift (window_rounded _ _ _) _

theorem window_upperPart (b : ℝ) : Window (g.upperPart b) :=
  by
    refine ⟨(g.window_envelope.sdiff (g.window_stadium b)).measurable.inter ?_,
      g.window_envelope.bounded.subset (fun _ h => h.1.1)⟩
    rw [ofPred_and]
    exact (measurableSet_le Complex.continuous_re.abs.measurable measurable_const).inter
      (measurableSet_le measurable_const Complex.measurable_im)

theorem window_outerPart (b : ℝ) : Window (g.outerPart b) :=
  by
    refine ⟨(g.window_envelope.sdiff (g.window_stadium b)).measurable.inter ?_,
      g.window_envelope.bounded.subset (fun _ h => h.1.1)⟩
    rw [ofPred_or]
    exact (measurableSet_lt measurable_const Complex.continuous_re.abs.measurable).union
      (measurableSet_lt Complex.measurable_im measurable_const)

theorem window_history (b r : ℝ) : Window (g.history b r) :=
  (g.window_stadium b).union ((g.window_upperPart b).inter (g.window_stadium r))

theorem disjoint_parts (b : ℝ) : Disjoint (g.upperPart b) (g.outerPart b) := by
  refine Set.disjoint_left.mpr fun _ h k => ?_
  exact k.2.elim h.2.1.not_gt fun e => by linarith only [e,h.2.2,g.d_pos]

variable {g} {n : ℕ} {r : ℝ}

theorem stadium_body (hn : 0 < n) (hx : r*g.s ≤ g.X) : g.stadium r ⊆ g.body n r :=
  fun _ hz => tube_subset_rounded hn (mul_nonneg zero_le_two (sub_nonneg.mpr hx)) _ hz

end UniqueCFT.Geometry.Crown.Layout
end
