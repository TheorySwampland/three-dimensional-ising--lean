module

public import NonzeroQFT.RegularityNativeMirror
import Mathlib.Tactic.Linarith

/-! Separation between the endpoint supports in (A35). -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- The translated endpoint center, reflected on side zero. -/
def insertionEndpointCenter (i : Fin 3) (N : ℕ) (t : ℝ) {k : ℕ}
    (p : Fin k → Point 2) (a : Fin k × Fin 2) : Point 2 :=
  if a.2 = 0 then (coordinateFieldMirror i).reflect (p a.1 + ((N : ℝ) * t) • Pi.single i 1)
  else p a.1 + ((N : ℝ) * t) • Pi.single i 1

theorem insertionEndpointCenter_time (i : Fin 3) (N : ℕ) (t : ℝ) {k : ℕ}
    (p : Fin k → Point 2) (a : Fin k × Fin 2) :
    insertionEndpointCenter i N t p a i =
      if a.2 = 0 then -(p a.1 i + (N : ℝ) * t) else p a.1 i + (N : ℝ) * t := by
  by_cases h : a.2 = 0 <;>
    simp [insertionEndpointCenter, coordinateFieldMirror_reflect_apply, h, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]

/-- Distinct endpoints on the same side retain their original separation.
Endpoints on opposite sides are separated by their time coordinates. -/
theorem insertionEndpointCenter_gap_le_dist (i : Fin 3) (N : ℕ) {k : ℕ} {t ρ : ℝ}
    (p : Fin k → Point 2) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (htime : ∀ j, ρ ≤ p j i)
    (hsep : ∀ j l, j ≠ l → ρ ≤ dist (p j) (p l)) {a b : Fin k × Fin 2} (hab : a ≠ b) :
    ρ ≤ dist (insertionEndpointCenter i N t p a) (insertionEndpointCenter i N t p b) := by
  have hcross (u v : Fin k × Fin 2) (hu : u.2 = 0) (hv : v.2 ≠ 0) :
      ρ ≤ dist (insertionEndpointCenter i N t p u) (insertionEndpointCenter i N t p v) := by
    refine le_trans ?_ (dist_le_pi_dist _ _ i)
    rw [insertionEndpointCenter_time, insertionEndpointCenter_time, ite_eq_left hu, ite_eq_right hv,
      Real.dist_eq]
    linarith [htime u.1, htime v.1, mul_nonneg (Nat.cast_nonneg N) ht,
      neg_le_abs (-(p u.1 i + (N : ℝ) * t) - (p v.1 i + (N : ℝ) * t))]
  by_cases ha : a.2 = 0
  · by_cases hb : b.2 = 0
    · have hfirst : a.1 ≠ b.1 := fun h => hab (Prod.ext h (ha.trans hb.symm))
      simpa [insertionEndpointCenter, ha, hb, (coordinateFieldMirror_reflect_isometry i).dist_eq,
        dist_add_right] using hsep a.1 b.1 hfirst
    · exact hcross a b ha hb
  · by_cases hb : b.2 = 0
    · rw [dist_comm]
      exact hcross b a hb ha
    · have hside : a.2 = b.2 := by omega
      have hfirst : a.1 ≠ b.1 := fun h => hab (Prod.ext h hside)
      simpa [insertionEndpointCenter, ha, hb, dist_add_right] using hsep a.1 b.1 hfirst

/-- Perturbing each of two distinct endpoints by at most `ρ / 4` leaves
separation at least `ρ / 2`. -/
theorem insertionEndpoint_gap_le_dist (i : Fin 3) (N : ℕ) {k : ℕ} {t ρ η : ℝ}
    (p : Fin k → Point 2) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (htime : ∀ j, ρ ≤ p j i)
    (hsep : ∀ j l, j ≠ l → ρ ≤ dist (p j) (p l)) (hη : η ≤ ρ / 4)
    {a b : Fin k × Fin 2} (hab : a ≠ b) {x y : Point 2}
    (hx : dist x (insertionEndpointCenter i N t p a) ≤ η)
    (hy : dist y (insertionEndpointCenter i N t p b) ≤ η) : ρ / 2 ≤ dist x y := by
  have hcenter := insertionEndpointCenter_gap_le_dist i N p ht hρ htime hsep hab
  have hdist := dist_triangle4_left x y (insertionEndpointCenter i N t p a)
    (insertionEndpointCenter i N t p b)
  linarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
