module

public import UniqueCFT.Observation.Collision.Observable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local input for the collision estimate

The first three bounds are the one-site estimate, the reference pair
derivative, and the centered two-site estimate. For the triple the
observable chooses the centered or raw form from the internal geometry.
All distances are in physical units.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

variable {X B Ω : Type*} [PseudoMetricSpace X] [Fintype Ω] {N : ℕ}

/-- A width used at this finite separation cutoff. -/
def Regime.Level (s : Regime) (N : ℕ) (w : ℝ) : Prop :=
  w = s.l ∨ ∃ i : Fin N, w = s.width i

theorem Regime.Level.pos {s : Regime} {w : ℝ} (h : s.Level N w) : 0 < w := by
  rcases h with rfl | ⟨i, rfl⟩
  · exact s.pos
  · exact s.width_pos i

/-- A bound on a velocity component and its Lipschitz constant. -/
structure Velocity (v : X → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  bound : ∀ x, |v x| ≤ H
  diff : ∀ x y, |v x - v y| ≤ H * dist x y

/-- The pair projection retains a fixed multiple of the pair distance
even when its third-label witness is near the outer cutoff. -/
def Geometry.pairWidth (g : Geometry) (d u : ℝ) : ℝ := max (u / g.A) (g.A * d)

theorem Geometry.pairWidth_le (g : Geometry) {d u : ℝ} (hu : 0 < u) (hd : g.A * d < u) :
    g.pairWidth d u ≤ u := max_le
  (div_le_self hu.le (by linarith [g.large])) hd.le

theorem Geometry.pairWidth_outer (g : Geometry) {d : ℝ} (hd : 0 ≤ d) (hc : g.small d) :
    g.pairWidth d g.s.l / 4 ≤ g.s.l / (2 * g.A) := by
  have hA := g.A_pos
  have h : g.A * d ≤ g.s.l / g.A := by
    rw [le_div_iff₀ hA]
    refine le_trans ?_ hc.le
    rw [mul_assoc, mul_comm d]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hd) hA.le
  rw [pairWidth, max_eq_left h]
  have hl := g.s.pos
  field_simp
  linarith

namespace Signals

/-- One-site, pair and triple predictions. Only moving sites need a
field-free neighborhood. The reference derivative is only needed where
the two velocities differ. -/
structure Channels (S : Signals Ω X) (g : Geometry) (p : B → Ω → ℝ)
    (v : X → ℝ) (P : ℝ) (N : ℕ) : Prop where
  nonneg : 0 ≤ P
  single : ∀ z, v z ≠ 0 → ∀ w, g.s.Level N w →
    Prediction p S.ξ z (w / (g.A * (g.A + 1))) (fun σ => S.delta σ z) (P * w ^ (-1 - g.s.γ))
  reference : ∀ x y, v x ≠ v y → ∀ d : Fin N, g.s.bin d (dist x y) →
    g.small (dist x y) →
    |S.pair x y| ≤ P * (g.s.width d ^ (-1 : ℝ) * g.s.width d ^ (-2 * g.s.γ))
  pair : ∀ x y, v x ≠ 0 → ∀ (d : Fin N) (u : ℝ), g.s.Level N u →
    g.s.bin d (dist x y) → g.small (dist x y) → g.A * dist x y < u →
    Prediction p S.ξ x (g.pairWidth (dist x y) u / 4) (S.centeredPair x y)
      (P * (g.s.width d ^ (-1 : ℝ) * u ^ (-2 * g.s.γ)))
  triple : ∀ y : Fin 3 → X, v (y 0) ≠ 0 → ∀ (d u : Fin N) (t : ℝ), g.s.Level N t →
    g.s.bin d (dist (y 0) (y 1)) → g.s.bin u (dist (y 1) (y 2)) →
    g.small (dist (y 0) (y 1)) → dist (y 0) (y 1) ≤ dist (y 0) (y 2) →
    g.A * span y 0 1 2 ≤ t →
    Prediction p S.ξ (y 0) (t / 2) (S.triple g y)
      (P * (g.s.width d ^ (-1 : ℝ) * g.s.width u ^ (-2 * g.s.γ) * t ^ (-g.s.γ)))

variable {S : Signals Ω X} {g : Geometry} {p : B → Ω → ℝ} {v : X → ℝ} {H P : ℝ}

private theorem velocity_prediction {F : Ω → ℝ} {z : X} {r r' a : ℝ}
    (hv : Velocity v H) (hP : 0 ≤ P) (ha : 0 ≤ a) (hr : r ≤ r')
    (hp : v z ≠ 0 → Prediction p S.ξ z r F (P * a)) :
    Prediction p S.ξ z r' (fun σ => v z * F σ) (H * P * a) := by
  by_cases h : v z = 0
  · apply Prediction.of_bound
    intro σ
    simp only [h, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg hv.nonneg hP) ha
  · apply ((hp h).const_mul (v z)).mono hr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hv.bound _) (mul_nonneg hP ha)

namespace Channels

variable (hs : S.Channels g p v P N) (hv : Velocity v H)
include hs hv

theorem predict_single (y : Fin 1 → X) {w r : ℝ}
    (hw : g.s.Level N w) (hr : w / (g.A * (g.A + 1)) ≤ r) :
    Prediction p S.ξ (y 0) r (S.localDerivative g v y 0 0) (H * P * w ^ (-1 - g.s.γ)) := by
  rw [single_eq]
  exact velocity_prediction hv hs.nonneg (Real.rpow_nonneg hw.pos.le _) hr
    (fun h => hs.single _ h _ hw)

theorem predict_pair (y : Fin 2 → X) {d : Fin N} {u r : ℝ}
    (hu : g.s.Level N u) (hd : g.s.bin d (dist (y 0) (y 1)))
    (hc : g.small (dist (y 0) (y 1))) (ha : g.A * dist (y 0) (y 1) < u)
    (hr : g.pairWidth (dist (y 0) (y 1)) u / 4 ≤ r) :
    Prediction p S.ξ (y 0) r (S.localDerivative g v y 0 1)
      (H * P * (g.s.width d ^ (-1 : ℝ) * u ^ (-2 * g.s.γ))) := by
  rw [pair_eq _ _ _ hc]
  have hd' := g.s.width_pos d
  have hu' := hu.pos
  exact velocity_prediction hv hs.nonneg (by positivity) hr
    (fun h => hs.pair _ _ h d u hu hd hc ha)

theorem predict_triple (y : Fin 3 → X) {d u : Fin N} {t r : ℝ}
    (ht : g.s.Level N t) (hd : g.s.bin d (dist (y 0) (y 1)))
    (hu : g.s.bin u (dist (y 1) (y 2))) (hc : g.small (dist (y 0) (y 1)))
    (hj : dist (y 0) (y 1) ≤ dist (y 0) (y 2))
    (ha : g.A * span y 0 1 2 ≤ t) (hr : t / 2 ≤ r) :
    Prediction p S.ξ (y 0) r (S.localDerivative g v y 0 1)
      (H * P * (g.s.width d ^ (-1 : ℝ) * g.s.width u ^ (-2 * g.s.γ) * t ^ (-g.s.γ))) := by
  rw [triple_eq]
  have hd' := g.s.width_pos d
  have hu' := g.s.width_pos u
  have ht' := ht.pos
  exact velocity_prediction hv hs.nonneg (by positivity) hr
    (fun h => hs.triple y h d u t ht hd hu hc hj ha)

/-- The inverse distance is absorbed before the reference term is
summed over its dyadic levels. -/
theorem predict_correction (y : Fin 2 → X) {d : Fin N}
    (hd : g.s.bin d (dist (y 0) (y 1))) (hc : g.small (dist (y 0) (y 1))) :
    Prediction p S.ξ (y 0) 0 (S.observable v g (.cancellation d) y)
      (H * P * g.s.width d ^ (-2 * g.s.γ)) := by
  rw [correction_eq]
  apply Prediction.of_bound
  intro σ
  have h₁ := hv.nonneg
  have h₂ := hs.nonneg
  have h₃ := g.s.width_pos d
  by_cases he : v (y 0) = v (y 1)
  · simp only [he, sub_self, zero_mul, zero_div, abs_zero]
    positivity
  have hk := hs.reference _ _ he d hd hc
  have hdiff := (hv.diff (y 0) (y 1)).trans (mul_le_mul_of_nonneg_left hd.2 h₁)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ H * g.s.width d * (P * (g.s.width d ^ (-1 : ℝ) * g.s.width d ^ (-2 * g.s.γ))) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hdiff hk (abs_nonneg _) (by positivity))
        (by norm_num)
    _ = H * P * g.s.width d ^ (-2 * g.s.γ) / 2 := by
      rw [Real.rpow_neg_one]
      field_simp
    _ ≤ _ := half_le_self (by positivity)

end Channels
end Signals
end UniqueCFT.Observation.Collision
end
