module

public import UniqueCFT.Entropy.SweepMean
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! A straight sweep of an open disk. Describing the horizontal slices
makes the overlap law exact, even at the endpoints of the trajectory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set

variable {r a b c d y : ℝ} {z : ℂ}

/-- Half the length of the horizontal chord at height y. -/
def chord (r y : ℝ) : ℝ := √(r ^ 2 - y ^ 2)

theorem continuous_chord (r : ℝ) : Continuous (chord r) :=
  Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))

theorem chord_pos (hy : |y| < r) : 0 < chord r y :=
  Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2))

theorem chord_le (hy : |y| < r) : chord r y ≤ r :=
  Real.sqrt_le_iff.mpr ⟨(abs_nonneg y).trans hy.le, sub_le_self _ (sq_nonneg _)⟩

/-- Horizontal sweep of the radius-r disk with center moving from a to b. -/
def tube (r a b : ℝ) : Set ℂ :=
  {z | |z.im| < r ∧ a - chord r z.im < z.re ∧ z.re < b + chord r z.im}

/-- The open rectangular part between the endpoint centers. -/
def strip (r a b : ℝ) : Set ℂ := {z | |z.im| < r ∧ a < z.re ∧ z.re < b}

theorem mem_tube : z ∈ tube r a b ↔
    |z.im| < r ∧ a - chord r z.im < z.re ∧ z.re < b + chord r z.im := Iff.rfl

theorem mem_strip : z ∈ strip r a b ↔
    |z.im| < r ∧ a < z.re ∧ z.re < b := Iff.rfl

theorem strip_subset_tube (r a b : ℝ) : strip r a b ⊆ tube r a b := by
  rintro z ⟨hy,hl,hr⟩
  have hc := chord_pos hy
  exact ⟨hy, by linarith, by linarith⟩

theorem window_tube (r a b : ℝ) : Window (tube r a b) := by
  constructor
  · have hc := (continuous_chord r).comp Complex.continuous_im
    exact ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
      ((isOpen_lt (continuous_const.sub hc) Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (continuous_const.add hc)))).measurableSet
  · refine isBounded_iff_forall_norm_le.mpr ⟨|a| + |b| + r + r, ?_⟩
    rintro z ⟨hy,hl,hr⟩
    have hc := chord_le hy
    have hx : |z.re| ≤ |a| + |b| + r := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le a, abs_nonneg b]
      · linarith [le_abs_self b, abs_nonneg a]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx hy.le)

theorem window_strip (r a b : ℝ) : Window (strip r a b) :=
  ⟨((isOpen_lt Complex.continuous_im.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))).measurableSet,
    (window_tube r a b).bounded.subset (strip_subset_tube r a b)⟩

/-- A stationary sweep is the Euclidean open disk. -/
theorem tube_singleton (r a : ℝ) : tube r a a = Metric.ball (a : ℂ) r := by
  ext z
  rw [mem_tube, Metric.mem_ball, dist_eq_norm]
  have hs : ‖z - a‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  constructor
  · rintro ⟨hy,hl,hu⟩
    have hr := (abs_nonneg _).trans hy.le
    have hx : |z.re - a| < chord r z.im := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [chord, Real.lt_sqrt (abs_nonneg _), sq_abs] at hx
    rw [← sq_lt_sq₀ (norm_nonneg _) hr, hs]
    linarith
  · intro h
    have hy : |z.im| < r := by simpa using (Complex.abs_im_le_norm (z - a)).trans_lt h
    have hx : |z.re - a| < chord r z.im := by
      rw [chord, Real.lt_sqrt (abs_nonneg _), sq_abs]
      have h' := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.le)).mpr h
      rw [hs] at h'
      linarith
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    exact ⟨hy,by linarith,by linarith⟩

theorem tube_mono (ha : a ≤ b) (hc : c ≤ d) (r : ℝ) : tube r b c ⊆ tube r a d := by
  rintro z ⟨hy,hl,hr⟩
  exact ⟨hy,by linarith,by linarith⟩

/-- The slice description is equivalent to sweeping all disks on the segment. -/
theorem mem_tube_iff_exists (hab : a ≤ b) :
    z ∈ tube r a b ↔ ∃ t ∈ Icc a b, ‖z - (t : ℂ)‖ < r := by
  constructor
  · rintro ⟨hy,hl,hr⟩
    let t := max a (min z.re b)
    have ht : t ∈ Icc a b :=
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    refine ⟨t, ht, ?_⟩
    rw [← dist_eq_norm, ← Metric.mem_ball, ← tube_singleton, mem_tube]
    have hc := chord_pos hy
    unfold t
    refine ⟨hy, ?_, ?_⟩
    · rw [sub_lt_iff_lt_add, max_lt_iff]
      exact ⟨by linarith, (min_le_left _ _).trans_lt (by linarith)⟩
    · rw [← sub_lt_iff_lt_add]
      exact (lt_min (by linarith) (by linarith)).trans_le (le_max_right _ _)
  · rintro ⟨t,⟨ht,ht'⟩,hz⟩
    rw [← dist_eq_norm, ← Metric.mem_ball, ← tube_singleton] at hz
    exact tube_mono ht ht' r hz

theorem tube_inter (hab : a ≤ b) (hcd : c ≤ d) (r : ℝ) :
    tube r a c ∩ tube r b d = tube r b c := by
  ext z
  exact ⟨fun hz => ⟨hz.1.1,hz.2.2.1,hz.1.2.2⟩,
    fun hz => ⟨tube_mono hab le_rfl r hz, tube_mono le_rfl hcd r hz⟩⟩

theorem tube_union (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (r : ℝ) :
    tube r a c ∪ tube r b d = tube r a d := by
  refine Subset.antisymm (union_subset (tube_mono le_rfl hcd r) (tube_mono hab le_rfl r)) ?_
  rintro z ⟨hy,hl,hr⟩
  by_cases h : z.re < c + chord r z.im
  · exact Or.inl ⟨hy,hl,h⟩
  · exact Or.inr ⟨hy, by linarith [chord_pos hy],hr⟩

/-- At most the two endpoint disks are lost when the caps are cut off. -/
theorem tube_sdiff_strip_subset (r a b : ℝ) :
    tube r a b \ strip r a b ⊆ Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r := by
  rw [← tube_singleton, ← tube_singleton]
  rintro z ⟨⟨hy,hl,hr⟩,hn⟩
  have hc := chord_pos hy
  by_cases h : a < z.re
  · have hb : b ≤ z.re := le_of_not_gt (fun h' => hn ⟨hy,h,h'⟩)
    exact Or.inr ⟨hy,by linarith,hr⟩
  · exact Or.inl ⟨hy,hl,by linarith⟩

theorem average_tube_shift {S : Finset Site → ℝ} (hs : TranslationInvariant S)
    (r a b : ℝ) : average S (tube r a b) = average S (tube r 0 (b - a)) := by
  apply average_translate hs (window_tube _ _ _) (window_tube _ _ _) (-(a : ℂ))
  intro z
  simp only [mem_tube, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, neg_zero, zero_add]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

end UniqueCFT.Entropy.Sweep
end
