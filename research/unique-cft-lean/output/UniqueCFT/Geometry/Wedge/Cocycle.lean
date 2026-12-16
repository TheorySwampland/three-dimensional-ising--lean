module

public import UniqueCFT.Geometry.Wedge.Conjugate
import Mathlib.Tactic.Linarith

/-!
# Comparing the two modular corners by distance

The four matrix corners enter through exact intertwining at fixed time.
Only one bounded test operator is needed in the estimate. The two finite
cocycles need agree approximately on the vacuum alone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.Corner

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The two vectors y and c are the images of tests in the upper right
and lower right corner. Their left-hand images have distance d. -/
structure Witness (Ω y c e : H) (d K η : ℝ) where
  U : Motion H
  V : Motion H
  A : H →L[ℂ] H
  B : H →L[ℂ] H
  E : H →L[ℂ] H
  exterior : e = E Ω
  commuteU : U e = E (U Ω)
  commuteV : V e = E (V Ω)
  upper : U y = B (U Ω)
  lower : V c = A (V Ω)
  state : dist (B (U Ω)) (A (U Ω)) = d
  bound : ‖A‖ + ‖E‖ ≤ K
  defect : dist (U Ω) (V Ω) ≤ η

variable {Ω y c e : H} {d K η : ℝ}

theorem Witness.estimate (h : Witness Ω y c e d K η) :
    dist y c ≤ d + 2 * dist c e + K * η := by
  have hc : dist (h.V c) (h.U c) ≤ 2 * dist c e + ‖h.E‖ * dist (h.U Ω) (h.V Ω) := by
    have he : dist (h.V e) (h.U e) ≤ ‖h.E‖ * dist (h.U Ω) (h.V Ω) := by
      rw [dist_comm, h.commuteU, h.commuteV]
      exact h.E.dist_le_opNorm _ _
    have ht := dist_triangle (h.V c) (h.V e) (h.U c)
    have hs := dist_triangle (h.V e) (h.U e) (h.U c)
    rw [h.V.isometry.dist_eq] at ht
    rw [h.U.isometry.dist_eq, dist_comm e c] at hs
    linarith only [he, ht, hs]
  have ht := dist_triangle (h.U y) (h.V c) (h.U c)
  rw [h.U.isometry.dist_eq, h.upper, h.lower] at ht
  have hs := dist_triangle (h.B (h.U Ω)) (h.A (h.U Ω)) (h.A (h.V Ω))
  rw [h.state] at hs
  have hk := mul_le_mul h.bound h.defect dist_nonneg
    (le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) h.bound)
  rw [add_mul] at hk
  rw [h.lower] at hc
  linarith only [ht, hs, hk, hc, h.A.dist_le_opNorm (h.U Ω) (h.V Ω)]

/-- At fixed geometry the approximation index m can be sent to infinity
independently of the next geometric limit. -/
def Comparison (Ω y c e : H) (d K : ℝ) (η : ℕ → ℝ) : Prop :=
  ∃ (Y C : ℕ → H) (D : ℕ → ℝ),
    Tendsto Y atTop (𝓝 y) ∧ Tendsto C atTop (𝓝 c) ∧ Tendsto D atTop (𝓝 d) ∧
    ∀ᶠ m in atTop, Nonempty (Witness Ω (Y m) (C m) e (D m) K (η m))

theorem Comparison.le {η : ℕ → ℝ} (h : Comparison Ω y c e d K η)
    (hK : 0 ≤ K) {a : ℝ} (ha : ∃ᶠ m in atTop, η m < a) :
    dist y c ≤ d + 2 * dist c e + K * a := by
  obtain ⟨Y,C,D,hY,hC,hD,hW⟩ := h
  have hl := hY.dist hC
  have hr : Tendsto (fun m => D m + 2 * dist (C m) e + K * a) atTop
      (𝓝 (d + 2 * dist c e + K * a)) :=
    (hD.add (tendsto_const_nhds.mul (hC.dist tendsto_const_nhds))).add tendsto_const_nhds
  by_contra! hn
  obtain ⟨m, hm, ⟨w⟩, ht⟩ := (ha.and_eventually (hW.and (hr.eventually_lt hl hn))).exists
  exact (not_lt.mpr (w.estimate.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hm.le hK) _))) ht

end UniqueCFT.Geometry.Wedge.Corner
end
