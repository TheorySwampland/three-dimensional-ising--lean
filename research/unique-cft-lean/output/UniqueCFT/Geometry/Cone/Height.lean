module

public import UniqueCFT.Geometry.Cone.Cut

/-! From the common height measure on the two types of diamond to the
tilted average. Only the strip between the chosen baseline and the
shortest vertical diamond must have finite mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set

/-- Portion of the height plane counted above a constant baseline. -/
def strip (c : ℝ) (Q : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {w | c < w.2 ∧ w.2 ≤ Q w.1}

/-- A finite range of the common positive height representation. Here H
is the tilted reading in angle and L is the vertical reading in length.
The cutoff and intercept can change with ε. -/
def HeightReading (ν : Measure (ℝ × ℝ)) (ε t : ℝ) (H L : ℝ → ℝ) : Prop :=
  ∃ c b : ℝ, 0 < c ∧ c < ε / t ∧ ν (strip c (vertical t)) ≠ ⊤ ∧
    (∀ θ, H θ = b - ν.real (strip c (tilted ε t θ))) ∧
    ∀ a ∈ Icc t (t / ε), L a = b - ν.real (strip c (vertical a))

variable {ν : Measure (ℝ × ℝ)} {t ε : ℝ} {H L : ℝ → ℝ}

/-- The retained lengths stay precisely in the compact range on which the
positive height representation is used. -/
theorem length_mem (ht : 0 < t) (hε : 0 < ε) (he : ε ≤ 1) (θ : ℝ) :
    t / cut ε θ ∈ Icc t (t / ε) := by
  have hc := cut_mem he θ
  exact ⟨(le_div_iff₀ (hε.trans_le hc.1)).mpr (mul_le_of_le_one_right ht.le hc.2),
    div_le_div_of_nonneg_left ht.le hε hc.1⟩

private theorem strip_restrict (ν : Measure (ℝ × ℝ)) (c t : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (hle : ∀ y, f y ≤ 1 / t) :
    (ν.restrict (strip c (vertical t))).real {w | w.2 / (1 + w.1 ^ 2) ≤ f w.1} =
      ν.real (strip c (fun y => f y * (1 + y ^ 2))) := by
  have hm : MeasurableSet {w : ℝ × ℝ | w.2 / (1 + w.1 ^ 2) ≤ f w.1} :=
    measurableSet_le (by fun_prop) (hf.comp measurable_fst)
  rw [measureReal_def, Measure.restrict_apply hm, measureReal_def]
  congr 2
  ext w
  change (w.2 / (1 + w.1 ^ 2) ≤ f w.1 ∧ c < w.2 ∧ w.2 ≤ vertical t w.1) ↔
    (c < w.2 ∧ w.2 ≤ f w.1 * (1 + w.1 ^ 2))
  rw [div_le_iff₀ (show 0 < 1 + w.1 ^ 2 by positivity)]
  refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ?_⟩⟩
  simpa only [vertical, div_eq_inv_mul, mul_one] using
    mul_le_mul_of_nonneg_right (hle w.1) (show 0 ≤ 1 + w.1 ^ 2 by positivity)

/-- Rotation of the positive height measure equates the tilted angular
reading to the vertical reading at the varying lengths. -/
theorem HeightReading.equalMean (h : HeightReading ν ε t H L)
    (ht : 0 < t) (hε : 0 < ε) (he : ε ≤ 1) :
    EqualMean H (fun θ => L (t / cut ε θ)) := by
  obtain ⟨c, b, _, _, hfin, htilt, hvert⟩ := h
  let μ := ν.restrict (strip c (vertical t))
  let _ : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hfin.lt_top⟩
  let s (w : ℝ × ℝ) := w.2 / (1 + w.1 ^ 2)
  let φ (w : ℝ × ℝ) := phase w.1
  have hmean := (cut_average μ (s := s) (φ := φ) (by unfold s; fun_prop)
    (by unfold φ; fun_prop) ε t).const_sub b
  have hl (θ : ℝ) : cut ε θ / t ≤ 1 / t :=
    div_le_div_of_nonneg_right (cut_mem he θ).2 ht.le
  have heq : H = fun θ => b - μ.real {w | s w ≤ cut ε (θ - φ w) / t} := by
    funext θ
    rw [htilt θ, show tilted ε t θ = fun y => cut ε (θ - phase y) / t * (1 + y^2)
      from funext (tilted_eq ht ε θ)]
    exact congrArg (b - ·) (strip_restrict ν c t (f := fun y => cut ε (θ - phase y) / t)
      (by fun_prop) (fun _ => hl _)).symm
  have heq' : (fun θ => L (t / cut ε θ)) =
      fun θ => b - μ.real {w | s w ≤ cut ε θ / t} := by
    funext θ
    rw [hvert _ (length_mem ht hε he θ)]
    have hr : vertical (t / cut ε θ) = fun y => cut ε θ / t * (1 + y^2) := by
      funext y
      rw [vertical, div_div_eq_mul_div]
      ring
    rw [hr]
    exact congrArg (b - ·) (strip_restrict ν c t (f := fun _ => cut ε θ / t)
      measurable_const (fun _ => hl _)).symm
  rw [heq, heq']
  exact hmean

end UniqueCFT.Geometry.Cone
end
