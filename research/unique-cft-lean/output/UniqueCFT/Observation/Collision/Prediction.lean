module

public import UniqueCFT.Observation.Collision.Factor
import Mathlib.Tactic.Ring

/-!
# A bounded conditional replacement for an observable

One replacement must work for every exterior report and all exterior
positions. The proof below uses this identity only for the remaining
labels of a fixed cluster. In the spin model the replacement is an
ordinary zero-field boundary projection.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open Overlap

variable {X B Ω : Type*} [PseudoMetricSpace X] [Fintype Ω]

/-- A bounded observable that preserves all pairings with labels
outside the indicated hole. -/
def Prediction (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (z : X) (r : ℝ)
    (F : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ A : Ω → ℝ, (∀ σ, |A σ| ≤ a) ∧ ∀ (b : B) (m : ℕ) (x : Fin m → X),
    (∀ i, r ≤ dist z (x i)) →
      weightedMoment (p b) F ξ x = weightedMoment (p b) A ξ x

namespace Prediction

variable {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {z : X} {r r' a a' c : ℝ}
    {F G : Ω → ℝ}

theorem of_bound (h : ∀ σ, |F σ| ≤ a) : Prediction p ξ z r F a :=
  ⟨F, h, fun _ _ _ _ => rfl⟩

theorem mono (h : Prediction p ξ z r F a) (hr : r ≤ r') (ha : a ≤ a') :
    Prediction p ξ z r' F a' := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, fun σ => (hA σ).trans ha, fun b m x hx => he b m x (fun i => hr.trans (hx i))⟩

theorem const_mul (h : Prediction p ξ z r F a) (c : ℝ) :
    Prediction p ξ z r (fun σ => c * F σ) (|c| * a) := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨fun σ => c * A σ, fun σ => ?_, fun b m x hx => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA σ) (abs_nonneg c)
  · have aux (f : Ω → ℝ) : weightedMoment (p b) (fun σ => c * f σ) ξ x =
        c * weightedMoment (p b) f ξ x := by
      rw [weightedMoment, weightedMoment, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [aux, aux, he b m x hx]

theorem sub (h : Prediction p ξ z r F a) (h' : Prediction p ξ z r G a') :
    Prediction p ξ z r (fun σ => F σ - G σ) (a + a') := by
  obtain ⟨A, ha, he⟩ := h
  obtain ⟨A', ha', he'⟩ := h'
  refine ⟨fun σ => A σ - A' σ,
    fun σ => (abs_sub _ _).trans (add_le_add (ha σ) (ha' σ)), fun b m x hx => ?_⟩
  have aux (f g : Ω → ℝ) : weightedMoment (p b) (fun σ => f σ - g σ) ξ x =
      weightedMoment (p b) f ξ x - weightedMoment (p b) g ξ x := by
    simp only [weightedMoment, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [aux, aux, he b m x hx, he' b m x hx]

end Prediction

variable [MeasurableSpace X] {N n m : ℕ}

/-- Fixed positions occur on some active slice. -/
def Geometry.realized (g : Geometry) (ε : ℝ) {N : ℕ} (b : Branch N)
    (y : Fin b.removed → X) : Prop :=
  ∃ (n : ℕ) (l : Fin 4 → Fin n) (x : Fin n → X), g.active ε l b x ∧ x ∘ b.fixed l = y

namespace Signals

variable (S : Signals Ω X) (g : Geometry) (p : B → Ω → ℝ) (v : X → ℝ)
    {ε H P : ℝ}

/-- The input needed from the spin model after the local cancellations. -/
def Projected (ε H P : ℝ) (N : ℕ) : Prop :=
  ∀ (b : Branch N) (y : Fin b.removed → X), g.realized ε b y →
    Prediction p S.ξ (y b.anchor) (g.hole b) (S.observable v g b y) (H * P * g.s.amplitude b)

variable {S g p v} [MeasurableSpace B]

theorem Projected.conditional (h : S.Projected g p v ε H P N) :
    (S.terms p v n).Conditional g ε p S.ξ H P N := by
  intro l b m o y hy
  obtain ⟨x, hx⟩ := hy
  have hr : g.realized ε b y := ⟨n, l, assemble o.e y x, hx, o.fixed_assemble y x⟩
  obtain ⟨A, ha, he⟩ := h b y hr
  refine ⟨fun _ => A, fun _ => measurable_const, fun _ => ha, fun z u hu => ?_⟩
  have hext (i : Fin m) : g.hole b ≤ dist (y b.anchor) (u i) :=
    (g.mem_boxes o hu.2 i (Set.mem_univ i)).1
  rw [S.contribution_eq p v g ε o z hu, he z m u hext]

end Signals
end UniqueCFT.Observation.Collision
end
