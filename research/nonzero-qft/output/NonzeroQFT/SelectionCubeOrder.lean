module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
import Mathlib.Data.Finset.Interval

/-! Monotone upper and lower deviations of observables on finite spin patterns. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- The weighted sum of the spins encoded by a finite pattern. -/
noncomputable def weightedPatternSpin {S : Finset Site} (U : ↥S → ℝ)
    (p : ↥S → Bool) : ℝ :=
  ∑ i : ↥S, U i * (if p i then 1 else -1)

private theorem monotone_of_coordinate_steps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → ℝ)
    (hstep : ∀ p i, G (Function.update p i false) ≤ G (Function.update p i true)) :
    Monotone G := by
  let pattern (s : Finset ι) (i : ι) : Bool := decide (i ∈ s)
  have hpattern (p : ι → Bool) : pattern (Finset.univ.filter fun i => p i) = p := by
    funext i
    simp [pattern]
  have hmono : Monotone (fun s => G (pattern s)) := by
    refine Finset.monotone_iff_forall_le_insert.mpr ?_
    intro s i hi
    have hoff : Function.update (pattern s) i false = pattern s := by simp [pattern, hi]
    have hon : Function.update (pattern s) i true = pattern (insert i s) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [pattern]
      · simp [pattern, hj]
    simpa only [hoff, hon] using hstep (pattern s) i
  intro p q hpq
  have hsub : (Finset.univ.filter fun i => p i) ⊆ (Finset.univ.filter fun i => q i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Bool.le_iff_imp.mp (hpq i) hi
  simpa only [hpattern] using hmono hsub

/-- Flipping a coordinate changes the weighted sum by twice its weight, so any
observable with coordinate differences bounded by these increments can be added to
or subtracted from the sum while preserving monotonicity. -/
theorem monotone_weightedPatternSpin_add_sub {S : Finset Site} (U : ↥S → ℝ)
    (F : (↥S → Bool) → ℝ)
    (hLip : ∀ p i, |F (Function.update p i true) - F (Function.update p i false)| ≤ 2 * U i) :
    Monotone (weightedPatternSpin U + F) ∧ Monotone (weightedPatternSpin U - F) := by
  have hspin (p : ↥S → Bool) (i : ↥S) :
      weightedPatternSpin U (Function.update p i true) -
        weightedPatternSpin U (Function.update p i false) = 2 * U i := by
    unfold weightedPatternSpin
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  constructor
  · apply monotone_of_coordinate_steps
    intro p i
    have h := (abs_le.mp (hLip p i)).1
    simp only [Pi.add_apply]
    linarith [hspin p i]
  · apply monotone_of_coordinate_steps
    intro p i
    have h := (abs_le.mp (hLip p i)).2
    simp only [Pi.sub_apply]
    linarith [hspin p i]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
