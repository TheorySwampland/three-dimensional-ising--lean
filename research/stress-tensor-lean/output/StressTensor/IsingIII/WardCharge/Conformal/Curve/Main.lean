module

public import StressTensor.IsingIII.WardCharge.Conformal.Curve.Covariance

/-! Realize a full conformal generator on any finite separated
configuration by an actual curve of primary transformations. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open UniqueCFT (specialDenom specialMap)
open UniqueCFT.Observation (localFrame)
open Curve
open scoped Topology

variable {Δ : ℝ} {K : MixedKernel} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

/-- The mixed primary law holds along the curve whenever all the scalar
length factors are positive. -/
theorem motion_covariance (hp : IsPrimary Δ K) (hs : IsSeparated x y) (A : Fin k → Tensor)
    (g : Generator) {t : ℝ} (hr : 0 < ratio g t)
    (hx : ∀ i, 0 < specialDenom (t • g.c) (x i))
    (hy : ∀ j, 0 < specialDenom (t • g.c) (y j)) :
    weight Δ x y ((Curve.motion g).scale t) *
      K k m ((Curve.motion g).point t ∘ x) ((Curve.motion g).point t ∘ y)
        (fun i => transform ((Curve.motion g).frame t (x i)) (A i)) =
      K k m x y A := by
  have hk := (hp k m _ _ (special_separated hs hx hy)
    (fun i => transform (localFrame (t • g.c) (x i)) (A i))).1
    (spin g.R t) (t • g.b) (ratio g t) (spin_orthogonal g.hR t) hr
  rw [special_covariance hp hs A hx hy] at hk
  have hw := weight_ratio Δ x y hr (specialDenom (t • g.c)) hx hy
  have hm : K k m ((Curve.motion g).point t ∘ x) ((Curve.motion g).point t ∘ y)
        (fun i => transform ((Curve.motion g).frame t (x i)) (A i)) =
      ratio g t ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ)) *
        (weight Δ x y (specialDenom (t • g.c)) * K k m x y A) := by
    simpa only [Curve.motion, Function.comp_def, TwoPoint.transform_comp] using hk
  change weight Δ x y (fun u => ratio g t * (specialDenom (t • g.c) u)⁻¹) * _ = _
  rw [hm, mul_left_comm (ratio g t ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ))), ← mul_assoc, hw,
    Real.rpow_neg hr.le, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']

/-- Realize all four pieces of the generator at once. Finiteness gives
a common neighborhood of zero free of poles at every insertion. -/
theorem has_orbit (hp : IsPrimary Δ K) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (g : Generator) : HasOrbit Δ K g x y A := by
  refine ⟨Curve.motion g, fun i => motion_at g (x i), fun j => motion_at g (y j), ?_⟩
  have hd (u : Point 2) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < specialDenom (t • g.c) u :=
    (UniqueCFT.hasDerivAt_specialDenom (denom_pos g.c u)).continuousAt.eventually
      (lt_mem_nhds (denom_pos g.c u))
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ratio g t :=
    (ratio_deriv g).continuousAt.eventually (lt_mem_nhds (by rw [ratio_zero]; exact one_pos))
  filter_upwards [hr, eventually_all.mpr fun i => hd (x i), eventually_all.mpr fun j => hd (y j)]
    with t ht hx hy
  exact motion_covariance hp hs A g ht hx hy

end StressTensor.IsingIII.WardCharge.Conformal
