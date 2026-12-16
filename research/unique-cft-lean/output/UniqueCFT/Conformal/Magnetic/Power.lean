module

public import UniqueCFT.Conformal.Magnetic.Approximation
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Powers of a skew generator are specified only on the successive
domain vectors of the chosen orbit. The group law transports their
norm estimates to every node of the finite difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The jth derivative vector and the next derivative are supplied
at parameter zero, including the domain requirement. -/
structure Powers (U : ℝ → ℝ → Motion E) (v : ℝ → E) (g : ℝ → ℝ)
    (W : ℝ → ℕ → E) : Prop where
  zero : ∀ᶠ h : ℝ in 𝓝[>] 0, W h 0 = v h
  add : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t s x, U h (t+s) x = U h t (U h s x)
  derivative : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : ℕ,
    HasDerivAt (fun t => U h t (W h j)) (W h (j+1)) 0
  bound : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ‖W h j‖ ≤ C * g h

theorem orbit_shift_derivative {U : ℝ → Motion E} (ha : ∀ t s x, U (t+s) x = U t (U s x))
    {x y : E} (hd : HasDerivAt (fun s => U s x) y 0) (s : ℝ) :
    HasDerivAt (fun t => U t x) (U s y) s := by
  have ht := ((U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => U s (U t x)) (U s y) 0 at ht
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, ← ha, add_zero] using! ht.tendsto_slope_zero

theorem orbit_iterate {U : ℝ → Motion E} {w : ℕ → E}
    (ha : ∀ t s x, U (t+s) x = U t (U s x))
    (hd : ∀ j : ℕ, HasDerivAt (fun t => U t (w j)) (w (j+1)) 0)
    (j : ℕ) : iteratedDeriv j (fun t => U t (w 0)) = fun t => U t (w j) := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun s => (orbit_shift_derivative ha (hd j) s).deriv

variable {U : ℝ → ℝ → Motion E} {g : ℝ → ℝ} {v : ℝ → E} {W : ℝ → ℕ → E}

theorem Powers.smoothOrbit (h : Powers U v g W) : SmoothOrbit U v g where
  smooth := by
    filter_upwards [h.zero, h.add, h.derivative] with t hz ha hd
    rw [← hz]
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _
    rw [orbit_iterate ha hd j]
    exact fun t => (orbit_shift_derivative ha (hd j) t).differentiableAt
  bound j := by
    obtain ⟨C, hc⟩ := h.bound j
    refine ⟨C, ?_⟩
    filter_upwards [h.zero, h.add, h.derivative, hc] with t hz ha hd hb
    intro s
    rw [← hz, orbit_iterate ha hd j, (U t s).norm_map]
    exact hb

theorem Powers.tangent_eq (h : Powers U v g W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, tangent U v t = W t 1 := by
  filter_upwards [h.zero, h.derivative] with t hz hd
  rw [tangent, ← hz]
  exact (hd 0).deriv

end UniqueCFT.Magnetic
end
