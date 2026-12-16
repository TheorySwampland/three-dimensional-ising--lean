module

public import UniqueCFT.Entropy.Roll.Window
public import UniqueCFT.Geometry.Roll.Chain

/-! One logarithmic step and its two-step measuring annulus. The
hypothesis on the final conditional information is imposed on the
unmagnified pair of physical radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Set Real Metric
open MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s r t η δ y c v l ε T A x d : ℝ} {w : ℝ → ℝ}

def experiment (S : Finset Site → ℝ) (T A x t η : ℝ) :=
  let s := exp A
  let r := exp (2*x)*s
  Curve.reading S (exp T) (base s r t η)
    (Geometry.Collar.Band.wing s r t η true) (Geometry.Collar.Band.wing s r t η false)

theorem experiment_eq (S : Finset Site → ℝ) (T A x t η : ℝ) :
    experiment S T A x t η = middle S (exp (T+A)) (exp (T+(A+2*x))) t η := by
  rw [experiment, ← middle_eq S (exp_pos T), exp_add T A, exp_add T (A+2*x),
    exp_add A (2*x), mul_comm (exp (2*x))]

theorem step (ht : 0 < t) (hη : 0 < η) (hη' : -1 < t-η) (h₁ : t+η < 1)
    (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|) (hc : 0 < c)
    (hv : 0 < v) (hl : v ≤ δ) (hx : x ∈ Ioc (0:ℝ) (1/4))
    (he : exp (2*x)^2 - 1 ≤ δ*v/2) (hu : 8*(exp (2*x)^2-exp (2*x)*(t+η/2)) ≤ c^2)
    (hs : StripEntropy S M) (hm : Mask (angleMask w) ε) (he' : ε ≤ δ/4)
    (hy : 0 ≤ y) (hy' : 1+y ≤ exp x) (hd' : 0 ≤ d)
    (hg : experiment S T A x t η ≤ d*(exp (2*x)-1)) :
    2*δ^3 * (∫ u in A..(A+x), signal S y c (T+u)) ≤
      16*π * (∫ u in A..(A+2*x), masked S w v (T+u)) + (4*δ^2*d)*x := by
  let s := exp (T+A)
  let l := exp (T+(A+x))
  let r := exp (T+(A+2*x))
  have hx' := hx.1
  have hp : 0 < s := exp_pos _
  have hr : r = exp (2*x)*s := by
    unfold r s
    rw [← add_assoc, exp_add (T+A), mul_comm]
  have hl' : r = exp x * l := by
    unfold r l
    rw [show T+(A+2*x) = T+(A+x)+x by ring, exp_add (T+(A+x)), mul_comm]
  have hh : Valid s r t η :=
    ⟨hp,exp_lt_exp.mpr (by linarith),hη,hη',h₁⟩
  have h₀ : s ≤ l := exp_le_exp.mpr (by linarith)
  have h₂ : l ≤ r := exp_le_exp.mpr (by linarith)
  have h₃ : (1+y)*l ≤ r := (mul_le_mul_of_nonneg_right hy' (hp.le.trans h₀)).trans_eq hl'.symm
  have h₄ : r^2-s^2 ≤ δ*v*s^2/2 := by
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s)]
  have h₅ : 8*(r^2-r*s*(t+η/2)) ≤ c^2*s^2 := by
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  have hn := annulus hh hδ hd hv hl h₄ hs hm he' hc (by positivity) h₅ h₀ h₂ h₃ hy
  have hB : A ≤ A+2*x := by linarith
  unfold s r l at hn
  rw [signal_log S y c T (show A ≤ A+x by linarith), bill_log S w v T hB,
    ← intervalIntegral.integral_of_le hB, ← experiment_eq] at hn
  refine hn.trans (add_le_add le_rfl ?_)
  have hz := hg.trans (mul_le_mul_of_nonneg_left (Geometry.Roll.increment hx.1 hx.2) hd')
  exact (mul_le_mul_of_nonneg_left hz (sq_nonneg δ)).trans_eq (by ring)

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
