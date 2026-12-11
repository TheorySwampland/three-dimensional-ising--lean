module

public import NonGaussianQFT.Fourier.TransversePlane
import NonGaussianQFT.Mirror.Bond

/-!
# Reflection positivity of transverse Fourier slices

The two choices of mirror give the two parities of the Hankel forms. Apply
each real reflection inequality to the real and imaginary parts of a weighted
plane wave, then exhaust the transverse plane with finite supports.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open Filter Transverse
open scoped Topology

private theorem cov_pair (ν : CriticalState) (i : Fin 3) (n s t : ℕ) (x y : Plane) (a b : ℝ) :
    cov ν (Finsupp.single (place i s x) a)
      (shift (Pi.single i (-(n : ℤ))) (mirror i (Finsupp.single (place i t y) b))) =
    a * b * spinCorrelation ν (place i (↑(n+s+t : ℕ)) (y - x)) := by
  simp only [shift, mirror, Finsupp.domLCongr_single, Equiv.coe_addRight, cov,
    Finsupp.linearCombination_single, LinearMap.smul_apply, applySum, smul_eq_mul, reflected_pair,
    mul_assoc]

/-- The height map need not be injective. In the test profile all coefficients
at a given lattice site are added together before applying reflection positivity. -/
private theorem finite_pairing (ν : CriticalState) (i : Fin 3) {ι : Type} [Fintype ι]
    (d : ι → ℕ) (c : ι → ℝ) (n : ℕ) (hn : n ≤ 1) (S : Finset Plane) (b : Plane → ℝ) :
    0 ≤ ∑ k, ∑ l, ∑ x ∈ S, ∑ y ∈ S, c k * b x * (c l * b y) *
      spinCorrelation ν (place i (↑(n+d k+d l : ℕ)) (y - x)) := by
  let u : Profile := ∑ k, ∑ x ∈ S, Finsupp.single (place i (d k) x) (c k * b x)
  have hu (z : Site) (hz : z ∈ u.support) : 0 ≤ z i := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hz
    simp only [u, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
    have he : place i (d k) x ≠ z := by
      rintro rfl
      simp at h
    exact Finsupp.single_eq_of_ne he.symm
  refine (cov_reflect_shift_nonneg ν i n (by omega) u hu).trans_eq ?_
  simp only [u, map_sum (cov ν), LinearMap.sum_apply]
  simp only [map_sum, cov_pair]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Add the two real pairings to obtain the real part of the plane character
at the displacement. Longitudinal damping factors into the two tests. -/
private theorem finite_hankel (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ)
    (θ : Fin 3 → ℝ) (i : Fin 3) {ι : Type} [Fintype ι] (d : ι → ℕ) (c : ι → ℝ)
    (n : ℕ) (hn : n ≤ 1) (S : Finset Plane) :
    0 ≤ ∑ k, ∑ l, c k * c l * (ρ^(n+d k+d l) * ∑ x ∈ S, ∑ y ∈ S,
      Transverse.weight ρ x * Transverse.weight ρ y *
        (spinCorrelation ν (place i (↑(n+d k+d l : ℕ)) (y-x)) * (character θ i (y-x)).re)) := by
  have h := finite_pairing ν i d (fun k => c k * ρ^(d k)) n hn S
  have hr := h (fun z => Transverse.weight ρ z * (character θ i z).re)
  have hi := h (fun z => Transverse.weight ρ z * (character θ i z).im)
  refine (mul_nonneg (pow_nonneg hp.le n) (add_nonneg hr hi)).trans_eq ?_
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [character_sub_re, pow_add, pow_add]
  ring

/-- Both unshifted and once-shifted Hankel forms of the damped transverse
Fourier slice are nonnegative for arbitrary families of nonnegative heights. -/
theorem slice_hankel_family (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (θ : Fin 3 → ℝ) (i : Fin 3) (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → ℝ)
    (n : ℕ) (hn : n ≤ 1) :
    0 ≤ ∑ k, ∑ l, c k * c l * slice (damped ν ρ) θ i ((n + d k + d l : ℕ) : ℤ) := by
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun l _ =>
      (tendsto_slice ν hp hl θ i (n+d k+d l)).const_mul (c k * c l))
  exact Eventually.of_forall (finite_hankel ν hp θ i d c n hn)

/-- In particular, every leading principal Hankel matrix is positive semidefinite. -/
theorem slice_hankel (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (θ : Fin 3 → ℝ) (i : Fin 3) (j : ℕ) (hj : j ≤ 1) (N : ℕ) (a : Fin N → ℝ) :
    0 ≤ ∑ k, ∑ l, a k * a l * slice (damped ν ρ) θ i ((k.val + l.val + j : ℕ) : ℤ) := by
  simpa only [Nat.add_assoc, Nat.add_comm j] using
    slice_hankel_family ν hp hl θ i (Fin N) Fin.val a j hj

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
