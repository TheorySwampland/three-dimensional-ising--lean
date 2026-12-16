module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sharp trapezoid error for the drift of the moving disk.
Use the endpoint quadratic bounds at the intersection of the two
extremal slope constraints. No second derivative is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set

variable {b c : ℝ → ℝ} {K : ℝ}

theorem arm_tangent_upper (hc : ∀ t, HasDerivAt c (2*b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (x z : ℝ) :
    c z - 2*b x*(z-x) - K*(z-x)^2 ≤ c x := by
  let F (t : ℝ) := c t - 2*b x*(t-x) - K*(t-x)^2
  have hd (t : ℝ) : HasDerivAt F (2*b t - 2*b x - K*(2*(t-x))) t := by
    have h := (hasDerivAt_id' t).sub_const x
    simpa [F] using! ((hc t).sub (h.const_mul (2*b x))).sub ((h.pow 2).const_mul K)
  have he : F x = c x := by simp [F]
  change F z ≤ _
  rw [← he]
  rcases le_total x z with hz | hz
  · have ha : AntitoneOn F (Ici x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      have hh := (abs_le.mp (hb t x)).2
      rw [abs_of_nonneg (sub_nonneg.mpr ht')] at hh
      rw [(hd t).deriv]
      linarith only [hh]
    exact ha (show x ∈ Ici x from le_rfl) hz hz
  · have ha : MonotoneOn F (Iic x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic x)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ≤ x := interior_subset ht
      have hh := (abs_le.mp (hb t x)).1
      rw [abs_of_nonpos (sub_nonpos.mpr ht')] at hh
      rw [(hd t).deriv]
      linarith only [hh]
    exact ha hz (show x ∈ Iic x from le_rfl) hz

private theorem drift_upper (hK : 0 < K) (hc : ∀ t, HasDerivAt c (2*b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (x y : ℝ) :
    c y - c x - (b x + b y)*(y-x) ≤ (K^2*(y-x)^2 - (b y-b x)^2)/(2*K) := by
  have hc' (t : ℝ) : HasDerivAt (fun s => -c s) (2 * -b t) t := by
    simpa only [mul_neg] using! (hc t).neg
  have hb' (s t : ℝ) : |-b s - -b t| ≤ K * |s-t| := by
    rw [show -b s - -b t = -(b s - b t) by ring, abs_neg]
    exact hb s t
  let z := (x + y + (b y - b x) / K) / 2
  have h₁ := arm_tangent_upper hc hb x z
  have h₂ := arm_tangent_upper (b := fun s => -b s) hc' hb' y z
  refine le_trans (b := 2*b x*(z-x) + K*(z-x)^2 - 2*b y*(z-y) + K*(z-y)^2 -
    (b x+b y)*(y-x)) ?_ ?_
  · linarith only [h₁,h₂]
  · apply le_of_eq
    unfold z
    field_simp
    ring

theorem arm_drift (hK : 0 < K) (hc : ∀ t, HasDerivAt c (2*b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (x y : ℝ) :
    |c y - c x - (b x + b y)*(y-x)| ≤ (K^2*(y-x)^2 - (b y-b x)^2)/(2*K) := by
  refine abs_le.mpr ⟨?_, drift_upper hK hc hb x y⟩
  have h := drift_upper hK hc hb y x
  rw [sub_sq_comm x y, sub_sq_comm (b x) (b y)] at h
  linarith only [h]

end UniqueCFT.Geometry.Pulse
end
