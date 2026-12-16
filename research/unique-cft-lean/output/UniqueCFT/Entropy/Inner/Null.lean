module

public import UniqueCFT.Entropy.Inner.Cap
public import UniqueCFT.Entropy.SweepContinuity
public import UniqueCFT.Entropy.SweepScore

/-! No two distinct lattice points tie on a prescribed moving cap.
Root the first point by displacement averaging. The orientation of
the second is then uniform on a circle, with at most finitely many ties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open scoped ComplexConjugate

private theorem finite_coordinate {f : Circle → ℂ} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ a, ‖f a‖ = d) (x : ℝ) :
    {a : Circle | (f a).re = x}.Finite := by
  let y := Real.sqrt (d^2 - x^2)
  let B : Set ℂ := {Complex.mk x y, Complex.mk x (-y)}
  have hb : B.Finite := (finite_singleton _).insert _
  apply (hb.preimage hf.injOn).subset
  intro a ha
  change (f a).re = x at ha
  have he : ‖f a‖ ^ 2 = d ^ 2 := by rw [hd]
  rw [Complex.sq_norm, Complex.normSq_apply, ha] at he
  have hu : |(f a).im| = y := by
    unfold y
    rw [show d ^ 2 - x ^ 2 = (f a).im ^ 2 by linarith only [he], Real.sqrt_sq_eq_abs]
  change f a ∈ B
  rcases eq_or_eq_neg_of_abs_eq hu with h | h
  · exact Or.inl (Complex.ext ha h)
  · exact Or.inr (Complex.ext ha h)

theorem finite_shift_circle {w x : ℂ} (hw : w ≠ 0) (hx : x ≠ 0) (r : ℝ) :
    {a : Circle | ‖rotation a w + x‖ = r}.Finite := by
  let f (a : Circle) := rotation a w * conj x
  have hf : Function.Injective f := by
    intro a b hab
    exact Circle.ext (mul_right_cancel₀ hw (mul_right_cancel₀ (by simpa using hx : conj x ≠ 0) hab))
  have hd (a : Circle) : ‖f a‖ = ‖w‖ * ‖x‖ := by
    simp only [f, norm_mul, LinearIsometryEquiv.norm_map, Complex.norm_conj]
  apply (finite_coordinate hf hd ((r^2 - ‖w‖^2 - ‖x‖^2) / 2)).subset
  intro a ha
  have h₁ : ‖rotation a w + x‖^2 = r^2 := congrArg (fun t : ℝ => t^2) ha
  have h₂ : ‖rotation a w‖^2 = ‖w‖^2 := by rw [LinearIsometryEquiv.norm_map]
  simp only [mem_ofPred_eq, f, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem finite_shift_line {w : ℂ} (hw : w ≠ 0) (x : ℂ) (r : ℝ) :
    {a : Circle | (rotation a w + x).im = r}.Finite := by
  let f (a : Circle) := rotation a w * Complex.I
  have hf : Function.Injective f := fun _ _ h =>
    Circle.ext (mul_right_cancel₀ hw (mul_right_cancel₀ Complex.I_ne_zero h))
  have hd (a : Circle) : ‖f a‖ = ‖w‖ := by
    simp only [f, norm_mul, LinearIsometryEquiv.norm_map, Complex.norm_I, mul_one]
  apply (finite_coordinate hf hd (x.im - r)).subset
  intro a ha
  simp only [mem_ofPred_eq, f, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im] at ha ⊢
  linarith only [ha]

private theorem ae_offset {A : Set ℂ} (hA : Window A) {E : Set (ℂ × ℂ)}
    (hE : MeasurableSet E)
    (h : ∀ x ∈ A, ∀ w : ℂ, w ≠ 0 → {a : Circle | (x, rotation a w + x) ∈ E}.Finite)
    (j : Site) (hj : j ≠ 0) :
    ∀ᵐ ω ∂law, ∀ i ∈ sites ω A, (position ω i, position ω (j+i)) ∉ E := by
  classical
  let g (a : Circle) (x : ℂ) := if (x, rotation a (embed j) + x) ∈ E then (1 : ℝ) else 0
  have hg : Measurable (Function.uncurry g) := by
    have ht : Measurable (fun p : Circle × ℂ => (p.2, rotation p.1 (embed j) + p.2)) :=
      measurable_snd.prodMk (((Circle.measurable_coe.comp measurable_fst).mul_const
        (embed j)).add measurable_snd)
    exact Measurable.ite (ht hE) measurable_const measurable_const
  have hb (a x) : |g a x| ≤ 1 := by unfold g; split <;> norm_num
  have hz : (∫ ω, scoreSum g A ω ∂law) = 0 := by
    rw [integral_scoreSum hg hb hA]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hw : embed j ≠ 0 := fun he => hj (embed_injective (he.trans (map_zero embed).symm))
    have he : ∀ᵐ a ∂orientation, (x, rotation a (embed j) + x) ∉ E := by
      rw [ae_iff]
      simpa only [not_not] using (h x hx (embed j) hw).measure_zero orientation
    exact integral_eq_zero_of_ae (he.mono fun _ hn => ite_eq_right hn)
  have hn (a x) : 0 ≤ g a x := by unfold g; split <;> norm_num
  have ht := (integral_eq_zero_iff_of_nonneg
    (fun ω => show 0 ≤ scoreSum g A ω from Finset.sum_nonneg (fun _ _ => hn _ _))
    (integrable_scoreSum hg hb hA)).mp hz
  filter_upwards [ht] with ω hω
  intro i hi
  rw [position_add]
  intro he
  have hle : g ω.1 (position ω i) ≤ scoreSum g A ω := Finset.single_le_sum
    (f := fun k => g ω.1 (position ω k)) (fun _ _ => hn _ _) hi
  rw [hω, show g ω.1 (position ω i) = 1 from ite_eq_left he] at hle
  exact not_le.mpr zero_lt_one hle

/-- A relation with only finitely many bad orientations at every
fixed root and nonzero displacement is absent almost surely. -/
theorem ae_distinct_pairs {A : Set ℂ} (hA : Window A) {E : Set (ℂ × ℂ)}
    (hE : MeasurableSet E)
    (h : ∀ x ∈ A, ∀ w : ℂ, w ≠ 0 → {a : Circle | (x, rotation a w + x) ∈ E}.Finite) :
    ∀ᵐ ω ∂law, ∀ i ∈ sites ω A, ∀ j : Site, j ≠ i → (position ω i, position ω j) ∉ E := by
  have ha : ∀ᵐ ω ∂law, ∀ j : Site, j ≠ 0 →
      ∀ i ∈ sites ω A, (position ω i, position ω (j+i)) ∉ E := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · exact (ae_offset hA hE h j hj).mono fun _ h' _ => h'
  filter_upwards [ha] with ω hω
  intro i hi j hj
  simpa only [sub_add_cancel] using hω (j-i) (sub_ne_zero.mpr hj) i hi

end UniqueCFT.Entropy.Sweep.Inner
end
