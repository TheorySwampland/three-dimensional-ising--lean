module

public import UniqueCFT.Geometry.ArcChart
import Mathlib.Topology.Maps.Proper.Basic

/-! Borel description of the physical patch, independent of the
particular global Lipschitz extension used to prove the torque identity.
The angle is fixed and both radii vary freely. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set MeasureTheory

def Above (s : Set Plane) (z : ℂ) : Prop := ∃ p ∈ s, p.1 = z.re ∧ p.2 ≤ z.im

def active (R r a : ℝ) (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < (p₄ R r a).1 ∧ 0 < z.im

def region (R r a : ℝ) : Set ℂ :=
  {z | active R r a z ∧ ¬ Above (chain R r a) z} ∪
  {z | ¬ active R r a z ∧ ‖z‖ < R + 2 * r}

variable {g : CapGraph} {R r a : ℝ}

theorem Patch.above (h : Patch g R r a) {z : ℂ} (hz : active R r a z) :
    Above (chain R r a) z ↔ g.height z.re ≤ z.im := by
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    rwa [← hx, h.trace _ hp]
  intro hi
  have hm : z.re ∈ Prod.fst '' chain R r a := by
    rw [(h.tiny.graph h.outer h.inner).1.extent]
    exact ⟨hz.1.le, hz.2.1.le⟩
  obtain ⟨p, hp, hx⟩ := hm
  exact ⟨p, hp, hx, by rwa [← h.trace _ hp, hx]⟩

theorem Patch.body_eq (h : Patch g R r a) : g.body = region R r a := by
  ext z
  by_cases hz : active R r a z
  · have hx : z ∈ g.strip := by
      refine ⟨?_, hz.2.2⟩
      rw [abs_of_pos hz.1]
      linarith [h.endx, hz.2.1, g.short, g.pos]
    simp only [g.on_strip hx, region, mem_union, mem_ofPred, hz, h.above hz, not_le, not_true_eq_false,
      false_and, or_false, true_and]
  have ho : z ∈ g.body ↔ ‖z‖ < g.T := by
    by_cases hl : z.re ≤ 0
    · exact g.outside (Or.inl hl)
    by_cases hr : g.b ≤ z.re
    · exact g.outside (Or.inr hr)
    have hy : z.im ≤ 0 :=
      le_of_not_gt fun ht => hz ⟨lt_of_not_ge hl, h.endx ▸ lt_of_not_ge hr, ht⟩
    exact g.low (by linarith [g.pos])
  simp [region, hz, ho, h.radius]

theorem above_union (s t : Set Plane) (z : ℂ) :
    Above (s ∪ t) z ↔ Above s z ∨ Above t z := by
  constructor
  · rintro ⟨p, hp | hp, he⟩
    · exact Or.inl ⟨p, hp, he⟩
    exact Or.inr ⟨p, hp, he⟩
  rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
  · exact ⟨p, Or.inl hp, he⟩
  exact ⟨p, Or.inr hp, he⟩

theorem closed_above {X : Type*} [TopologicalSpace X] {p : X → Plane} {s : X → ℝ}
    {z : X → ℂ} (hp : Continuous p) (hs : Continuous s) (hz : Continuous z) (u v : Plane) :
    IsClosed {x | Above (arcSection (p x) u v (s x)) (z x)} := by
  let I := Icc (0 : ℝ) 1
  let f := fun w : X × I => arcPath (p w.1) u v (s w.1) w.2
  have hc : Continuous f := by
    unfold f arcPath circleArc arcEnd arcAngle normal
    fun_prop
  have ht : Continuous (fun w : X × I => z w.1) := hz.comp continuous_fst
  have he : {x | Above (arcSection (p x) u v (s x)) (z x)} =
      Prod.fst '' {w : X × I | (f w).1 = (z w.1).re ∧ (f w).2 ≤ (z w.1).im} := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hh⟩
      exact ⟨(x, ⟨t, ht⟩), hh, rfl⟩
    rintro ⟨⟨y, t⟩, hh, rfl⟩
    exact ⟨_, mem_image_of_mem _ t.property, hh⟩
  rw [he]
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isClosedMap_fst_of_compactSpace _
    ((isClosed_eq hc.fst (Complex.continuous_re.comp ht)).inter
      (isClosed_le hc.snd (Complex.continuous_im.comp ht)))

theorem measurable_region (a : ℝ) :
    MeasurableSet {x : (ℝ × ℝ) × ℂ | x.2 ∈ region x.1.1 x.1.2 a} := by
  let X := (ℝ × ℝ) × ℂ
  have hp : Continuous (fun x : X => p₀ x.1.1 x.1.2 a) := by unfold p₀; fun_prop
  have h₁ : Continuous (fun x : X => p₁ x.1.1 x.1.2 a) := by unfold p₁ arcEnd; fun_prop
  have h₂ : Continuous (fun x : X => p₂ x.1.1 x.1.2 a) := by unfold p₂ arcEnd; fun_prop
  have h₃ : Continuous (fun x : X => p₃ x.1.1 x.1.2 a) := by unfold p₃ arcEnd; fun_prop
  have h₄ : Continuous (fun x : X => p₄ x.1.1 x.1.2 a) := by unfold p₄ arcEnd; fun_prop
  have hu : IsClosed {x : X | Above (chain x.1.1 x.1.2 a) x.2} := by
    simp only [chain, above_union, ofPred_or]
    exact (((closed_above hp continuous_fst.snd continuous_snd _ _).union
      (closed_above h₁ continuous_fst.fst.neg continuous_snd _ _)).union
      (closed_above h₂ continuous_fst.snd continuous_snd _ _)).union
      (closed_above h₃ continuous_fst.fst.neg continuous_snd _ _)
  have ha : IsOpen {x : X | active x.1.1 x.1.2 a x.2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd) h₄.fst).inter
        (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)))
  have hd : IsOpen {x : X | ‖x.2‖ < x.1.1 + 2 * x.1.2} :=
    isOpen_lt continuous_snd.norm (continuous_fst.fst.add (continuous_const.mul continuous_fst.snd))
  exact (ha.measurableSet.inter hu.measurableSet.compl).union
    (ha.measurableSet.compl.inter hd.measurableSet)

end UniqueCFT.Geometry.FourArc
end
