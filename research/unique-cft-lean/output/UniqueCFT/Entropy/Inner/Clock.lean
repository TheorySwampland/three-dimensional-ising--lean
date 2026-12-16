module

public import UniqueCFT.Entropy.Inner.Null
import Mathlib.Tactic.FunProp

/-! Radial and horizontal clocks for the same sampled tube. At a new
point of the moving cap, almost surely no other site is tied even in
the radial ordering. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {r u v s : ℝ} {ω : Circle × ℂ} {z : ℂ} {i j : Site}

/-- Distance to the horizontal segment from zero to s. -/
def radialTime (s : ℝ) (z : ℂ) :=
  if z.re ≤ 0 then ‖z‖ else if s ≤ z.re then ‖z - (s : ℂ)‖ else |z.im|

theorem measurable_radialTime : Measurable (Function.uncurry radialTime) := by
  unfold Function.uncurry radialTime
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

theorem radialTime_lt (hs : 0 ≤ s) : radialTime s z < r ↔ z ∈ tube r 0 s := by
  unfold radialTime
  split
  · rename_i hz
    rw [← dist_zero_right, ← mem_ball, ← Complex.ofReal_zero, ← tube_singleton]
    refine ⟨fun h => tube_mono le_rfl hs _ h, ?_⟩
    rintro ⟨hy, hl, _⟩
    exact ⟨hy, hl, by linarith [chord_pos hy]⟩
  · rename_i hz
    split
    · rename_i ht
      rw [← dist_eq_norm, ← mem_ball, ← tube_singleton]
      refine ⟨fun h => tube_mono hs le_rfl _ h, ?_⟩
      rintro ⟨hy, _, hu⟩
      exact ⟨hy, by linarith [chord_pos hy], hu⟩
    · rename_i ht
      exact ⟨fun hy => strip_subset_tube _ _ _ ⟨hy, lt_of_not_ge hz, lt_of_not_ge ht⟩,
        fun h => h.1⟩

theorem radialTime_nonneg (s : ℝ) (z : ℂ) : 0 ≤ radialTime s z := by
  unfold radialTime
  split_ifs <;> positivity

theorem cap_time_lt_re (hz : |z.im| < r) : capTime r z < z.re :=
  sub_lt_self _ (chord_pos hz)

theorem cap_time_radial (hz : |z.im| < r) (ht : 0 ≤ capTime r z) :
    radialTime (capTime r z) z = r := by
  have h := cap_time_lt_re hz
  rw [radialTime, ite_eq_right (ht.trans_lt h).not_ge, ite_eq_left h.le, cap_center_norm hz]

private theorem radial_ties_finite (hx : z ∈ wing r 0 v) {w : ℂ} (hw : w ≠ 0) :
    {a : Circle | radialTime (capTime r z) (rotation a w + z) = r}.Finite := by
  obtain ⟨hy, ht, _⟩ := mem_right_wing.mp hx
  have hr := (abs_nonneg _).trans_lt hy
  have hz : z ≠ 0 := by
    have h := ht.trans_lt (cap_time_lt_re hy)
    intro h₀
    simp [h₀] at h
  have ha : z - (capTime r z : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((cap_center_norm hy).symm ▸ hr)
  refine ((finite_shift_circle hw hz r).union
    ((finite_shift_circle hw ha r).union
      ((finite_shift_line hw z r).union (finite_shift_line hw z (-r))))).subset ?_
  intro a h
  simp only [mem_ofPred_eq, radialTime] at h
  simp only [mem_union, mem_ofPred_eq]
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rwa [← add_sub_assoc]))
  · exact Or.inr (Or.inr (eq_or_eq_neg_of_abs_eq h))

/-- A root encountered on the right cap is uniquely encountered in the
radial sweep with the two centers held fixed. -/
theorem ae_radial_unique (r v : ℝ) :
    ∀ᵐ ω ∂law, ∀ i ∈ sites ω (wing r 0 v), ∀ j : Site,
      j ≠ i → radialTime (arrival r ω i) (position ω j) ≠ r := by
  let E := {p : ℂ × ℂ | radialTime (capTime r p.1) p.2 = r}
  have he : MeasurableSet E := measurableSet_eq_fun
    (measurable_radialTime.comp (((continuous_capTime r).measurable.comp measurable_fst).prodMk
      measurable_snd)) measurable_const
  exact ae_distinct_pairs (window_wing _ _ _) he (fun _ hx _ hw => radial_ties_finite hx hw)

/-- In particular the order of presence on the moving right cap is
unambiguous, even though the entropy increment need not be positive. -/
theorem ae_arrival_inj (r v : ℝ) :
    ∀ᵐ ω ∂law, InjOn (arrival r ω) (sites ω (wing r 0 v)) := by
  filter_upwards [ae_radial_unique r v] with ω hω
  intro i hi j hj he
  by_contra hne
  have h := hω i hi j (Ne.symm hne)
  rw [he] at h
  exact h (cap_time_radial (entry_time hj).1 (entry_time hj).2.1)

end UniqueCFT.Entropy.Sweep.Inner
end
