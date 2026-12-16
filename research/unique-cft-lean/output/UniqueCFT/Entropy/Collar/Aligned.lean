module

public import UniqueCFT.Entropy.Collar.TrailRoot
public import UniqueCFT.Entropy.Collar.Cap
public import UniqueCFT.Entropy.Roll.Direction
import Mathlib.Tactic.Linarith

/-! Rotate the circular history into the coordinates of the straight
motion. At each time the displaced history lies in the straight sweep
up to that time together with the fixed rear enclosure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric UniqueCFT.Entropy.Sweep.Inner Inner.Polygon Geometry.Roll.Linear
open scoped ComplexConjugate

def aligned (i : Bool) (a d r ψ : ℝ) := rotation (Circle.exp a) ⁻¹' trail i d r ψ

variable {i : Bool} {a d r ψ M θ φ γ R b s κ h : ℝ} {S : Finset Site → ℝ}

theorem window_aligned (i : Bool) (a d r ψ : ℝ) : Window (aligned i a d r ψ) := by
  have hp := window_trail i d r ψ
  refine ⟨hp.measurable.preimage (rotation (Circle.exp a)).continuous.measurable,?_⟩
  obtain ⟨C,hC⟩ := hp.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨C,fun z hz => ?_⟩
  simpa only [LinearIsometryEquiv.norm_map] using hC (rotation (Circle.exp a) z) hz

theorem measurable_aligned {X : Type*} [MeasurableSpace X] (i : Bool) (a : ℝ)
    {d r ψ : X → ℝ} {v : X → ℂ} (hd : Measurable d) (hr : Measurable r)
    (hψ : Measurable ψ) (hv : Measurable v) :
    MeasurableSet {x | v x ∈ aligned i a (d x) (r x) (ψ x)} :=
  measurable_trail i hd hr hψ ((rotation (Circle.exp a)).continuous.measurable.comp hv)

theorem aligned_cost (S : Finset Site → ℝ) (i : Bool) (a d r ψ θ : ℝ) :
    rootCost S (aligned i a d r ψ) (capPoint r 0 θ) =
      rootCost S (trail i d r ψ) (capPoint r 0 (θ-a)) := by
  have hh (w : ℂ) : rotation (Circle.exp a) w + 0 ∈ trail i d r ψ ↔ w ∈ aligned i a d r ψ :=
    by rw [add_zero]; rfl
  rw [← rootCost_motion S _ _ hh,add_zero]
  have he := Roll.Guard.turn_cap r θ (θ-a)
  rw [sub_sub_cancel] at he
  rw [he]

theorem aligned_root (g : Gap d r) (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hψ : ψ ∈ Icc 0 (π/2)) (hφ : θ-a ∈ Icc 0 π) (i : Bool) :
    rootCost S (aligned i a d r ψ) (capPoint r 0 θ) =
      angular S d r ψ (if i then θ-a else π-(θ-a)) := by
  rw [aligned_cost,angular_trail g hs hf hψ hφ]

theorem aligned_inset (g : Run R κ h) (hb : b ∈ Icc 0 (1/128)) (ha : 0 ≤ cos γ)
    (hc : 0 < sin γ) (hh : h ≤ R*(sin γ)^2/64) (hs : s ∈ Icc 0 h)
    (hd : 3*live R κ s/2 ≤ d) (hψ : ψ ≤ π)
    {z : ℂ} (hz : z ∈ aligned i a d (live R κ s) ψ) :
    z+(s:ℂ) ∈ Geometry.Roll.Linear.swept R κ s ∨
      Geometry.Collar.Chart.Inset R b (sin γ) (rotation (Circle.exp (a+γ)) (z+(s:ℂ))) := by
  by_cases ht : ‖z‖ < live R κ s
  · left
    exact current_disk hs.1 (by rwa [mem_ball,dist_eq_norm,add_sub_cancel_right])
  have he : (Circle.exp γ : ℂ).re = cos γ := by simp
  have hg : (Circle.exp γ : ℂ).im = sin γ := by simp
  have hv := g.radius_le hs
  have hl : R-s ≤ live R κ s := by
    unfold live
    linarith only [mul_le_of_le_one_left hs.1 g.slope.2.le]
  right
  rw [← hg]
  refine trail_inset g.initial hb (Circle.norm_coe _) (ha.trans_eq he.symm) (hc.trans_eq hg.symm)
    (by rw [hg]; exact hs.2.trans hh) hl hv hd ?_ hz hψ ?_
  · rw [LinearIsometryEquiv.norm_map]
    exact le_of_not_gt ht
  have hh' : (Circle.exp γ : ℂ) * rotation (Circle.exp a) z =
      rotation (Circle.exp (a+γ)) z := by
    rw [add_comm,Circle.exp_add,rotation_apply,rotation_apply,Circle.coe_mul,mul_assoc]
  rw [hh',LinearIsometryEquiv.dist_map,dist_eq_norm,add_sub_cancel_left,
    Complex.norm_real,Real.norm_of_nonneg hs.1]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
