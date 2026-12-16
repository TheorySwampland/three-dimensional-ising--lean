module

public import UniqueCFT.Entropy.Repair.Bounds
public import UniqueCFT.Entropy.Loop.Quadrant
import Mathlib.Tactic.Linarith

/-! The separated entropy sum of the original loop is an actual
fixed-mesh observation on the two-radius test. Angular sweeps define
open families in the two radii, so no measurability of set-valued
maps is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Real Metric MeasureTheory Filter Geometry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset Site → ℝ} {M : ℝ} {d r R : Ω → ℝ}

/-- Bounded Borel windows within a common varying disk. -/
structure DiskFamily (D : Ω → ℝ) (A : Ω → Set ℂ) : Prop where
  window : ∀ x, Window (A x)
  graph : MeasurableSet {p : Ω × ℂ | p.2 ∈ A p.1}
  inside : ∀ x, A x ⊆ ball 0 (D x)

namespace DiskFamily

variable {A B : Ω → Set ℂ} {D : Ω → ℝ}

theorem union (ha : DiskFamily D A) (hb : DiskFamily D B) :
    DiskFamily D (fun x => A x ∪ B x) :=
  ⟨fun x => (ha.window x).union (hb.window x),ha.graph.union hb.graph,
    fun x => union_subset (ha.inside x) (hb.inside x)⟩

theorem diff (ha : DiskFamily D A) (hb : DiskFamily D B) :
    DiskFamily D (fun x => A x \ B x) :=
  ⟨fun x => (ha.window x).sdiff (hb.window x),ha.graph.diff hb.graph,
    fun x => sdiff_subset.trans (ha.inside x)⟩

theorem disk (hr : Measurable r) (hle : ∀ x, r x ≤ D x) :
    DiskFamily D (fun x => ball 0 (r x)) :=
  ⟨fun _ => window_ball _ _,measurableSet_lt
    (measurable_snd.dist measurable_const) (hr.comp measurable_fst),
    fun _ => ball_subset_ball (hle _)⟩

theorem orbit_open (a b : ℝ) :
    IsOpen {p : (ℝ × ℝ) × ℂ | p.2 ∈ ArcLoop.region p.1.1 p.1.2 a b} := by
  have he : {p : (ℝ × ℝ) × ℂ | p.2 ∈ ArcLoop.region p.1.1 p.1.2 a b} =
      ⋃ θ ∈ Icc a b, {p : (ℝ × ℝ) × ℂ | dist p.2 (ArcLoop.orbit p.1.1 θ) < p.1.2} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, ArcLoop.mem]
    constructor <;> rintro ⟨θ,hθ,h⟩ <;> exact ⟨θ,hθ,h⟩
  rw [he]
  apply isOpen_biUnion
  intro θ _
  exact isOpen_lt (continuous_snd.dist
    ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_const)) continuous_fst.snd

theorem orbit (hd : Measurable d) (hr : Measurable r) (hp : ∀ x, 0 < d x)
    (a b : ℝ) (hle : ∀ x, d x + r x ≤ D x) :
    DiskFamily D (fun x => ArcLoop.region (d x) (r x) a b) := by
  refine ⟨fun _ => ArcLoop.window _ _ _ _, ?_, ?_⟩
  · exact (((hd.prodMk hr).comp measurable_fst).prodMk measurable_snd)
      (orbit_open a b).measurableSet
  · intro x z hz
    obtain ⟨θ,_,hθ⟩ := ArcLoop.mem.mp hz
    apply mem_ball.mpr
    apply (dist_triangle z (ArcLoop.orbit (d x) θ) 0).trans_lt
    rw [dist_zero_right,ArcLoop.orbit_norm (hp x)]
    linarith only [hθ,hle x]

theorem measurable (ha : DiskFamily D A) (S : Finset Site → ℝ) :
    Measurable (fun x => average S (A x)) := by
  have hm : Measurable (fun t : Ω × (Circle × ℂ) => sites t.2 (A t.1)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_sites (ha.window _).bounded]
    exact measurableSet_setOfPred.mp
      ((measurable_fst.prodMk ((measurable_position i).comp measurable_snd)) ha.graph)
  have hf : Measurable (fun t : Ω × (Circle × ℂ) => S (sites t.2 (A t.1))) :=
    (measurable_of_countable S).comp hm
  exact hf.stronglyMeasurable.integral_prod_right.measurable

theorem observed (ha : DiskFamily D A) (h : StripEntropy S M) (hd : Observed μ D)
    (hp : ∀ x, 0 < D x) : Observed μ (fun x => average S (A x)) := by
  obtain ⟨C,hC⟩ := (((Observed.const μ π).mul (hd.mul hd)).mul (Observed.const μ M)).bounded
  refine ⟨ha.measurable S, C, ?_⟩
  filter_upwards [hC] with x hx
  rw [abs_of_nonneg (average_nonneg h.nonneg _)]
  apply (average_le_area h.site h.empty (ha.window x)).trans
  have hu := measureReal_mono (μ := volume) (ha.inside x) measure_ball_lt_top.ne
  rw [area_ball _ (hp x).le, sq] at hu
  exact (mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans (h.site 0 ∅))).trans
    ((le_abs_self _).trans hx)

end DiskFamily

/-- Two separated information terms before the fixed-angle upper estimate. -/
def separation (S : Finset Site → ℝ) (R r : ℝ) :=
  mutualCost S (loopQuarter R r 1) (loopQuarter R r (-1)) +
    exteriorCost S (ball 0 R) (ball 0 (R + 2 * r))

theorem observed_separation (h : StripEntropy S M) (hR : Observed μ R) (hr : Observed μ r)
    (hR' : ∀ x, 0 < R x) (hr' : ∀ x, 0 < r x) :
    Observed μ (fun x => separation S (R x) (r x)) := by
  let D := fun x => R x + 2 * r x
  have hd : Observed μ D := hR.add ((Observed.const _ _).mul hr)
  have he (x : Ω) : 0 < D x := add_pos (hR' x) (mul_pos two_pos (hr' x))
  have hp (x : Ω) : 0 < R x + r x := add_pos (hR' x) (hr' x)
  have hw (a b : ℝ) :=
    DiskFamily.orbit (D := D) (d := fun x => R x + r x) (hR.measurable.add hr.measurable) hr.measurable hp a b
      (fun x => by unfold D; linarith)
  have h₁ : DiskFamily D (fun x => loopQuarter (R x) (r x) 1) := by
    simpa only [ArcLoop.region,ArcLoop.path₀ (hp _),loopQuarter] using hw 0 (4 * angleWidth)
  have h₂ : DiskFamily D (fun x => loopQuarter (R x) (r x) (-1)) := by
    simpa only [ArcLoop.region,ArcLoop.path₂ (hp _),loopQuarter] using
      hw (8 * angleWidth) (12 * angleWidth)
  have h₃ := DiskFamily.disk (D := D) hR.measurable
    (fun x => le_add_of_nonneg_right (mul_pos two_pos (hr' x)).le)
  have h₄ := DiskFamily.disk (D := D) hd.measurable (fun _ => le_rfl)
  exact (((h₁.observed h hd he).add (h₂.observed h hd he)).sub
    ((h₁.union h₂).observed h hd he)).add
    (((h₃.observed h hd he).add (h₄.observed h hd he)).sub ((h₄.diff h₃).observed h hd he))

end UniqueCFT.Entropy.Sweep
end
