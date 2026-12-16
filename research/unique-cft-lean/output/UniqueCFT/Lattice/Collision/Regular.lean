module

public import UniqueCFT.Lattice.Collision.Channel
public import UniqueCFT.Lattice.Overlap.Sampling
public import UniqueCFT.Observation.Overlap.Regular
import Mathlib.Tactic.Linarith

/-! The actual even-grid sampler and integrability of finite-grid terms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Contact Mixing Observation.Collision Overlap
open MeasureTheory QFTInfra.Foundation

variable {R : ℝ} {D : Finset Site}

theorem even_sampling (hR : 0 < R) : Sampling (evenSite R) R :=
  ⟨fun x y => (evenSite_distance hR x y).1, fun x y => (evenSite_distance hR x y).2,
    evenSite_midpoint R⟩

/-- A two-site displacement in the chosen coordinate. -/
def displacement (i : Fin 3) : Site := 2 • (Pi.single i 1 : Site)

theorem displacement_le (i : Fin 3) : latticeRadius (displacement i) ≤ 2 := by
  refine Finset.sup_le fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp [displacement]
  · simp [displacement, Pi.single_eq_of_ne h]

/-- Physical signal, with zero extension outside the finite grid domain. -/
def field (ν : CriticalState) (D : Finset Site) (R : ℝ) (σ : ↥D → Bool) (x : Point 2) : ℝ :=
  unit ν R * spinAt D (evenSite R x) σ

/-- Skew reference kernel for one direction. -/
def pairKernel (ν : CriticalState) (D : Finset Site) (R : ℝ) (i : Fin 3) :=
  (signals ν D R (evenSite R) (displacement i)).pair

/-- The signal difference is the physical centered difference for every
point, including all cell boundaries. -/
theorem even_shift (ν : CriticalState) (D : Finset Site) (hR : 0 < R) (i : Fin 3) :
    signals ν D R (evenSite R) (displacement i) =
      Signals.of_shift (field ν D R) (2 / R) ((2 / R) • Pi.single i 1) (pairKernel ν D R i) :=
  signals_eq_shift ν D hR (fun x => evenSite_shift hR x i)

theorem pairKernel_skew (ν : CriticalState) (D : Finset Site) (R : ℝ)
    (i : Fin 3) (x y : Point 2) :
    pairKernel ν D R i x y = -pairKernel ν D R i y x :=
  signals_skew _ _ _ _ _ _ _

theorem spin_le (D : Finset Site) (x : Site) (σ : ↥D → Bool) : |spinAt D x σ| ≤ 1 := by
  by_cases h : x ∈ D
  · rw [spinAt_mem h]
    cases σ ⟨x, h⟩ <;> simp [DSS.sgn]
  · simp [spinAt, h]

theorem step_le_two (D : Finset Site) (x e : Site) (σ : ↥D → Bool) : |step D x e σ| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (spin_le _ _ _) (spin_le _ _ _)).trans_eq (by norm_num))

theorem reference_le_two (D : Finset Site) (x y e : Site) : |reference D x y e| ≤ 2 := by
  have h (i j : Site) : |expectation D (pairStep D i j e)| ≤ 2 := by
    apply average_bounded
    intro σ
    change |step D i e σ * spinAt D j σ| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spin_le _ _ _)).trans (step_le_two _ _ _ _)
  rw [reference, abs_div]
  norm_num
  linarith [abs_sub (expectation D (pairStep D x y e)) (expectation D (pairStep D y x e)),
    h x y, h y x]

theorem measurable_field (ν : CriticalState) (D : Finset Site) (R : ℝ) (σ : ↥D → Bool) :
    Measurable (field ν D R σ) :=
  (measurable_of_countable (fun i : Site => unit ν R * spinAt D i σ)).comp
    (evenSite_measurable R)

theorem field_le (ν : CriticalState) (D : Finset Site) (R : ℝ)
    (σ : ↥D → Bool) (x : Point 2) : |field ν D R σ x| ≤ unit ν R := by
  rw [field, abs_mul, abs_of_pos (unit_pos ν R)]
  exact mul_le_of_le_one_right (unit_pos _ _).le (spin_le _ _ _)

private theorem measurable_grid_pair (R : ℝ) (f : Site → Site → ℝ) :
    Measurable (fun z : Point 2 × Point 2 => f (evenSite R z.1) (evenSite R z.2)) := by
  have hm : Measurable (fun z : Point 2 × Point 2 => (evenSite R z.1, evenSite R z.2)) :=
    ((evenSite_measurable R).comp measurable_fst).prodMk
      ((evenSite_measurable R).comp measurable_snd)
  exact (measurable_of_countable (Function.uncurry f)).comp hm

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {μ : Measure (Point 2)} [IsFiniteMeasure μ] {a : ↥D → B}
    {v : Point 2 → ℝ} {H : ℝ}

theorem even_regular (ν : CriticalState) (R : ℝ) (i : Fin 3) (n : ℕ)
    (hv : Velocity v H) :
    ((signals ν D R (evenSite R) (displacement i)).terms (exteriorPrior a) v n).Regular ρ μ := by
  have hl : LipschitzWith ⟨H, hv.nonneg⟩ v :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact hv.diff x y
  refine Signals.terms_regular_of_bounded _ n (measurable_exteriorPrior a)
    (exteriorPrior_nonneg a) (exteriorPrior_sum a) (measurable_field ν D R) ?_ ?_
    hl.continuous.measurable ⟨_, field_le ν D R⟩ ?_ ?_ ⟨H, hv.bound⟩
  · intro σ
    exact (measurable_of_countable
      (fun j : Site => slope ν R * step D j (displacement i) σ)).comp
        (evenSite_measurable R)
  · exact measurable_grid_pair R (fun x y =>
      slope ν R * unit ν R * reference D x y (displacement i))
  · refine ⟨|slope ν R| * 2, fun σ x => ?_⟩
    simp only [signals, abs_mul]
    exact mul_le_mul_of_nonneg_left (step_le_two _ _ _ _) (abs_nonneg _)
  · refine ⟨|slope ν R * unit ν R| * 2, fun x y => ?_⟩
    simp only [signals, abs_mul]
    exact mul_le_mul_of_nonneg_left (reference_le_two _ _ _ _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end UniqueCFT.Lattice.Collision
end
