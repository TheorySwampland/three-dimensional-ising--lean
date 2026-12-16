module

public import UniqueCFT.Selection.PotentialMotionIntegral
public import UniqueCFT.Selection.PotentialMotion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Exact derivative of the moving-aperture potential. The cost of
decreasing the physical aperture is the angular work-density reading
minus the original density reading. No angular derivative of the raw
profile is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set Real
open scoped Topology

variable {U : ℝ × ℝ → ℝ → ℝ} {p ε α a b η C : ℝ} {d : ℕ}

/-- A continuous movement of the aperture, based at displacement zero. -/
def movingTable (α a b p v ε : ℝ) (U : ℝ × ℝ → ℝ → ℝ) (t h : ℝ) : ℝ :=
  radiusTable α a b (angularAt (powerDensity p) U (ε * exp (-(v * h)))) (t + h)

/-- At a fixed aperture the angular contribution is obtained by holding
the time shift common to the moving and stationary observations. -/
theorem AngularBounds.change_derivative (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t v : ℝ) :
    HasDerivAt (fun h => movingTable α a b p v ε U t h -
      radiusTable α a b (angularAt (powerDensity p) U ε) (t + h))
      (-v * angularPenalty α a b p ε U t) 0 := by
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), 3 / 4 ≤ exp (v * h) := by
    have hc : ContinuousAt (fun u => exp (v * u)) 0 := by fun_prop
    exact hc.eventually (le_mem_nhds (by norm_num : (3 / 4 : ℝ) < exp (v * 0)))
  apply (hU.motion_derivative hp hα hε t v).congr_of_eventuallyEq
  filter_upwards [hsmall, Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with h he hh
  rw [hU.motion_eq hp hα hε hh he,
    hU.motion_eq hp hα hε hh (by norm_num : (3 / 4 : ℝ) ≤ exp (0 * h))]
  simp only [movingTable, zero_mul, neg_zero, exp_zero, mul_one]

/-- Full derivative along the moving path from the stationary derivative
and a single angular penalty. -/
theorem AngularBounds.moving_derivative (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t v : ℝ) :
    HasDerivAt (movingTable α a b p v ε U t)
      (deriv (radiusTable α a b (angularAt (powerDensity p) U ε)) t -
        v * angularPenalty α a b p ε U t) 0 := by
  let M := radiusTable α a b (angularAt (powerDensity p) U ε)
  have hm : Differentiable ℝ M :=
    ((hU.growth (powerDensity.angleDensity hp) (powerDensity.measurable p) hε).data hα).differentiable hα
  have ht : HasDerivAt (fun h => M (t + h)) (deriv M t) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (hm (t + 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t)
  have he := (hU.change_derivative hp hα hε t v).add ht
  rw [neg_mul, neg_add_eq_sub] at he
  simpa only [Pi.add_def, M, sub_add_cancel] using he

/-- Positivity of the averaged work-density excess is a consequence
of ordinary angular monotonicity. -/
theorem AngularBounds.penalty_nonneg (hU : AngularBounds U a b η C d)
    (hp : 0 < p) (hα : 0 < α) (hε : ε ∈ Ioc 0 η) (t : ℝ) :
    0 ≤ angularPenalty α a b p ε U t := by
  have hd := (hU.change_derivative hp hα hε t 1).tendsto_slope_zero_right
  rw [neg_one_mul] at hd
  apply neg_nonpos.mp
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  have hscale : ε * exp (-(1 * u)) ≤ ε := mul_le_of_le_one_right hε.1.le
    (exp_le_one_iff.mpr (by linarith only [hu']))
  have he := hU.table_order (powerDensity.angleDensity hp) (powerDensity.measurable p)
    hα (mul_pos hε.1 (exp_pos _)) hε.2 hscale (t + u)
  simp only [zero_add, movingTable, mul_zero, neg_zero, exp_zero, mul_one, sub_self, sub_zero,
    smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hu').le (sub_nonpos.mpr he)

namespace AngularProfile

/-- The table at a real physical aperture, before discretizing its scale. -/
def read (P : AngularProfile) (ε : ℝ) := radiusTable P.α P.a P.b (angularAt P.ρ P.U ε)

/-- Angular price charged to a moving table. -/
def penalty (P : AngularProfile) (ε : ℝ) := angularPenalty P.α P.a P.b P.p ε P.U

theorem aperture_add (P : AngularProfile) (s h : ℝ) :
    P.aperture (s + h) = P.aperture s * exp (-(P.v * h)) := by
  unfold aperture
  rw [mul_assoc, ← exp_add, add_mul, neg_add, mul_comm h]

/-- The derivative formula applies at every point of a unit step. -/
theorem path_derivative (P : AngularProfile) (hρ : P.ρ = powerDensity P.p)
    (i : ℕ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (P.path i s)
      (deriv (P.read (P.aperture (i + u))) (s + u) -
        P.v * P.penalty (P.aperture (i + u)) (s + u)) u := by
  have hε : P.aperture (i + u) ∈ Ioc 0 P.η := ⟨P.positive _,
    (P.antitone (le_add_of_nonneg_right hu)).trans (P.admissible i).2⟩
  have hd := P.bounds.moving_derivative P.density.pos P.kernel hε (s + u) P.v
  let f := movingTable P.α P.a P.b P.p P.v (P.aperture (i + u)) P.U (s + u)
  have he : P.path i s = f ∘ (fun x => x - u) := by
    funext x
    simp only [f, Function.comp_apply, movingTable, path, hρ,
      ← P.aperture_add, add_assoc, add_sub_cancel]
  rw [he]
  unfold read penalty
  rw [hρ]
  rw [show (0 : ℝ) = u - u by simp] at hd
  simpa only [mul_one] using hd.comp (h := fun x => x - u) u ((hasDerivAt_id' u).sub_const u)

end AngularProfile

/-- A lower estimate on the stationary derivative after paying for
angular motion supplies the entire moving control. -/
theorem MovingControl.of_penalty {P : AngularProfile} {T : ℕ → ℕ} {A q : ℝ}
    (hρ : P.ρ = powerDensity P.p) (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hl : ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s → ∀ u ∈ Ioo (0 : ℝ) 1,
      -(A * q ^ i) ≤ deriv (P.read (P.aperture (i + u))) (s + u) -
        P.v * P.penalty (P.aperture (i + u)) (s + u)) :
    MovingControl P T A q := by
  refine MovingControl.of_derivative hA hq hq' ?_
  filter_upwards [hl] with k hk
  intro i hi s hs
  refine ⟨fun u hu => (P.path_derivative hρ i s hu.1).continuousAt.continuousWithinAt, ?_⟩
  intro u hu
  have hd := P.path_derivative hρ i s hu.1.le
  exact ⟨hd.differentiableAt, (hk i hi s hs u hu).trans_eq hd.deriv.symm⟩

end UniqueCFT.Selection
end
