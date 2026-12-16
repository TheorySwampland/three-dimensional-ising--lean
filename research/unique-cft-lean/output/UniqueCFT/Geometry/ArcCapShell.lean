module

public import UniqueCFT.Geometry.ArcCap

/-! The sine factor pays for deleting the two polar shells. Only the
unweighted integral on each fixed shell is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cap

open Real MeasureTheory Set

/-- Nonnegative disk deficit from inclusion of the active disk. -/
def Positive (q : Cap) : Prop := ∀ φ ∈ Icc 0 π, 0 ≤ q.deficit φ

theorem antitone {q : Cap} (hq : q.Positive) : AntitoneOn q.interior (Icc 0 π) := by
  intro a ha b hb hab
  apply sub_nonneg.mp
  rw [q.interior_diff ha.1 hab hb.2]
  have he : a / 2 ≤ b / 2 := by linarith
  apply add_nonneg
  · apply intervalIntegral.integral_nonneg he
    intro φ hφ
    have hh : φ ∈ Icc 0 π :=
      ⟨by linarith [ha.1, hφ.1], by linarith [hb.2, hφ.2, pi_pos]⟩
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hh.1 hh.2) (hq _ hh)
  · apply intervalIntegral.integral_nonneg he
    intro φ hφ
    have hh : φ ∈ Icc 0 π :=
      ⟨by linarith [ha.1, hφ.1], by linarith [hb.2, hφ.2, pi_pos]⟩
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hh.1 hh.2)
      (hq _ ⟨sub_nonneg.mpr hh.2, sub_le_self _ hh.1⟩)

/-- The two unweighted shells in (82), at scale β/4. -/
def shell (q : Cap) (β : ℝ) : ℝ :=
  (∫ φ in (β / 4)..(β / 2), q.deficit φ) +
    ∫ φ in (β / 4)..(β / 2), q.deficit (π - φ)

structure FiniteShell (q : Cap) (β : ℝ) : Prop where
  upper : IntervalIntegrable q.deficit volume (β / 4) (β / 2)
  lower : IntervalIntegrable (fun φ => q.deficit (π - φ)) volume (β / 4) (β / 2)

private theorem sine_bound {β : ℝ} (hb : 0 ≤ β) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (β / 4) (β / 2))
    (hp : ∀ φ ∈ Icc (β / 4) (β / 2), 0 ≤ f φ) :
    (∫ φ in (β / 4)..(β / 2), sin φ * f φ) ≤
      β / 2 * ∫ φ in (β / 4)..(β / 2), f φ := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith) (hf.continuousOn_mul continuous_sin.continuousOn)
    (hf.const_mul _)
  exact fun φ hφ => mul_le_mul_of_nonneg_right
    ((sin_le (by linarith [hφ.1] : 0 ≤ φ)).trans hφ.2) (hp φ hφ)

/-- The shell bound has a factor β and is summable over dyadic scales. -/
theorem shell_bound {q : Cap} (hq : q.Positive) {β : ℝ} (hb : 0 ≤ β) (hp : β ≤ π)
    (hf : q.FiniteShell β) :
    q.interior (β / 2) - q.interior β ≤ β / 2 * q.shell β := by
  rw [q.interior_diff (by linarith) (by linarith) hp,
    show β / 2 / 2 = β / 4 by ring, shell, mul_add]
  have h : ∀ φ ∈ Icc (β / 4) (β / 2), φ ∈ Icc 0 π :=
    fun _ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  exact add_le_add (sine_bound hb hf.upper fun φ hφ => hq φ (h φ hφ))
    (sine_bound hb hf.lower fun φ hφ =>
      hq _ ⟨sub_nonneg.mpr (h φ hφ).2, sub_le_self _ (h φ hφ).1⟩)

end UniqueCFT.Geometry.Cap
end
