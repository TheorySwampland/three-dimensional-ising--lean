module

public import NonGaussianQFT.Annulus.MovePin

/-! The deterministic comparison for avoidance extends to a finite mixture
of marks. A single sufficiently large ambient box works for all outcomes
of the marking experiment. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

open Filter

/-- Interchange the folded expectation and the random choice of a mark set. -/
theorem attached_keep_avg (m : Mark) (n : ℕ) (i : Fin 3) (x : Site) :
    Grid.attached n i (fun A => if x ∈ A then m.keep A else 0) =
      m.avg (fun W => Grid.attached n i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0)) := by
  induction m with
  | fixed W =>
    rw [avg_fixed]
    congr 1
    funext A
    by_cases hx : x ∈ A <;> simp [keep, hx]
  | mix p hp hp' a b ha hb =>
    have he (A : Finset Site) :
        (if x ∈ A then (mix p hp hp' a b).keep A else 0) =
          p * (if x ∈ A then a.keep A else 0) + (1 - p) * (if x ∈ A then b.keep A else 0) := by
      by_cases hx : x ∈ A <;> simp [keep, hx]
    simp only [he, Grid.attached_add, Grid.attached_const_mul, ha, hb, avg_mix]

/-- Averaging the deterministic bound incurs only the expected total pin cost. -/
theorem attached_keep_avg_le (m : Mark) (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (i : Fin 3) {x : Site} (hw : ∀ w ∈ m.support, 0 < w i) (hx : 0 < x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Grid.attached n i (fun A => if x ∈ A then m.keep A else 0) ≤
      m.avg (fun W => Grid.survivalLimit W x (reflectSite i x)) +
        pin ν i x * (2 * m.charge (pin ν i)) + ε := by
  have ht : ∀ᶠ n in atTop, ∀ W ∈ m.support.powerset,
      Grid.attached n i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0) ≤
        Grid.survivalLimit W x (reflectSite i x) +
          pin ν i x * (2 * ∑ w ∈ W, pin ν i w) + ε := by
    refine (eventually_all_finset _).mpr fun W hW => ?_
    have hp : ∀ w ∈ W, 0 < w i := fun w h' => hw w (Finset.mem_powerset.mp hW h')
    exact (Grid.attached_avoid_eventually_lt ν h i hp hx (lt_add_of_pos_right _ hε)).mono
      fun _ he => he.le
  filter_upwards [ht] with n hn
  rw [m.attached_keep_avg]
  refine (m.avg_mono fun W hW => hn W (Finset.mem_powerset.mpr hW)).trans_eq ?_
  rw [avg_add, avg_const, avg_add, avg_const_mul, avg_const_mul]
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark
end
