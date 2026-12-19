module

public import StressTensor.IsingIII.EvenCurrent.Variation.Integral
public import StressTensor.IsingIII.EvenCurrent.Weight.Main
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Take the first variation along each special conformal direction.
The derivative of the finite sum can be computed either pointwise
from the transported frame, or by differentiating each integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Radial
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology
open Function (update)

variable {m : ℕ} (f : Rank.Index m → Point 2 → ℝ)
    (hc : ∀ v, Continuous (f v)) (hk : ∀ v, HasCompactSupport (f v))
    (hz : ∀ᶠ b : Point 2 in 𝓝 0, ∀ v : Rank.Index m,
      (∫ x, ∑ w, frameWeight b x v w * f w x) = 0)

include hc hk hz

/-- A vanishing integral for nearby frames implies the integrated
first-variation identity for every Cartesian component. -/
theorem flux_variation (a : Fin 3) (v : Rank.Index m) :
    (∫ x : Point 2, 2 * ((∑ k, (x (v k) * f (update v k a) x -
      if v k = a then ∑ j : Fin 3, x j * f (update v k j) x else 0)) -
      (m : ℝ) * (x a * f v x))) = 0 := by
  let W (w : Rank.Index m) (z : ℝ × Point 2) := frameWeight (z.1 • axis a) z.2 v w
  have hW (w : Rank.Index m) (x : Point 2) : ContDiffAt ℝ 1 (W w) (0, x) := by
    have hd : 0 < specialDenom ((0 : ℝ) • axis a) x := by simp [specialDenom, sqLength]
    exact (contDiffAt_frameWeight hd v w).comp (0, x)
      (f := fun z : ℝ × Point 2 => (z.1 • axis a, z.2)) (by fun_prop)
  choose g hg hi hnear hint using fun w =>
    weighted_derivative (W w) (hW w) (f w) (hc w) (hk w)
  have ht : Tendsto (fun t : ℝ => t • axis a) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_smul] using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (axis a)
  have he : (fun t : ℝ => ∑ w, ∫ x, W w (t, x) * f w x) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually hz, eventually_all.mpr hnear] with t ht' hnear'
    rw [← integral_finsetSum _ (fun w _ => hnear' w)]
    exact ht' v
  have hzero : (∑ w, ∫ x, g w x) = 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hint w)).unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq he)
  rw [← integral_finsetSum _ (fun w _ => hi w)] at hzero
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) hzero
  exact (hasDerivAt_frameWeight_sum x v a (fun w => f w x)).unique
    (HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hg w x))

end StressTensor.IsingIII.EvenCurrent
end
