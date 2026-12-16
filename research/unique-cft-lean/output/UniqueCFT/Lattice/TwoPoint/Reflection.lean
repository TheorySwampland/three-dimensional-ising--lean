module

public import QFTModel.Ising3D.Definition
public import NonGaussianQFT.Energy.Reflection
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reflection Cauchy–Schwarz on the closed positive half-lattice. Pairing
a point source with a difference of two other sources controls increments of
the critical two-point function by correlations across the mirror. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The coordinate mirror is self-adjoint for the spin covariance. -/
theorem reflected_cov_symm (ν : CriticalState) (i : Fin 3) (u v : Profile) :
    cov ν v (mirror i u) = cov ν u (mirror i v) := by
  rw [cov_symm, ← cov_mirror ν i (mirror i u) v, mirror_mirror]

/-- The reflected form is positive semidefinite on profiles supported in
the closed half-space. No strict positivity of either diagonal is needed. -/
theorem reflected_cov_sq_le (ν : CriticalState) (i : Fin 3) (u v : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) (hv : ∀ x ∈ v.support, 0 ≤ x i) :
    cov ν u (mirror i v) ^ 2 ≤ cov ν u (mirror i u) * cov ν v (mirror i v) := by
  have hquad (t : ℝ) :
      0 ≤ cov ν u (mirror i u) * (t * t) + 2 * cov ν u (mirror i v) * t +
        cov ν v (mirror i v) := by
    have hs (x : Site) (hx : x ∈ (t • u + v).support) : 0 ≤ x i := by
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx | hx
      · exact hu x (Finsupp.support_smul hx)
      · exact hv x hx
    have h := cov_mirror_nonneg ν i (t • u + v) hs
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      reflected_cov_symm ν i u v] at h
    linarith only [h]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

/-- Reflecting a pair adds their normal coordinates and preserves their
tangential displacement. -/
theorem reflected_cov_single (ν : CriticalState) (i : Fin 3) (a b : Site) :
    cov ν (Finsupp.single a 1) (mirror i (Finsupp.single b 1)) =
      spinCorrelation ν (Function.update (b - a) i (a i + b i)) := by
  simp only [mirror, Finsupp.domLCongr_single, cov_eq, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
  rw [← ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.spinCorrelation_reflect ν _ i]
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [reflectSite_apply]
  · simp [hj, reflectSite_apply]

/-- Anchor the first source a distance k from the mirror. Translating the
two endpoint sources back by k yields the original pair of displacements. -/
private theorem two_point_reflection_aux (ν : CriticalState) (i : Fin 3) (x y : Site) (k : ℤ)
    (hk : 0 ≤ k) (hx : k ≤ x i) (hy : k ≤ y i) :
    (spinCorrelation ν x - spinCorrelation ν y) ^ 2 ≤
      spinCorrelation ν (Pi.single i (2 * k)) *
        (spinCorrelation ν (Pi.single i (2 * (x i - k))) +
          spinCorrelation ν (Pi.single i (2 * (y i - k))) -
          2 * spinCorrelation ν (Function.update (y - x) i (x i + y i - 2 * k))) := by
  let δ (a : Site) : Profile := Finsupp.single a 1
  let e : Site := Pi.single i k
  have hi : e i = k := by simp [e]
  have hs (a : Site) : (δ a).support = {a} := Finsupp.support_single _ one_ne_zero
  have hu (a : Site) (ha : a ∈ (δ e).support) : 0 ≤ a i := by
    rw [hs, Finset.mem_singleton] at ha
    rwa [ha, hi]
  have hv (a : Site) (ha : a ∈ (δ (x - e) - δ (y - e)).support) : 0 ≤ a i := by
    have hb := Finsupp.support_sub ha
    simp only [hs, Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> rw [Pi.sub_apply, hi] <;> omega
  have anchor (a : Site) :
      cov ν (δ e) (mirror i (δ (a - e))) = spinCorrelation ν a := by
    rw [reflected_cov_single]
    congr 1
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [e, hj]
  have diag (a : Site) : cov ν (δ a) (mirror i (δ a)) =
      spinCorrelation ν (Pi.single i (2 * a i)) := by
    rw [reflected_cov_single]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj, two_mul]
  have off : cov ν (δ (x - e)) (mirror i (δ (y - e))) =
      spinCorrelation ν (Function.update (y - x) i (x i + y i - 2 * k)) := by
    rw [reflected_cov_single, sub_sub_sub_cancel_right, Pi.sub_apply, Pi.sub_apply, hi]
    congr 2
    omega
  have h := reflected_cov_sq_le ν i (δ e) (δ (x - e) - δ (y - e)) hu hv
  simp only [map_sub, LinearMap.sub_apply, anchor, diag, reflected_cov_symm ν i (δ (x - e))
    (δ (y - e)), off, Pi.sub_apply, hi] at h
  refine h.trans_eq ?_
  ring

/-- The reflected increment estimate for the critical free state. -/
theorem two_point_reflection (ν : QFTModel.Ising3D.CriticalState) (i : Fin 3)
    (x y : QFTModel.Ising3D.Site) (k : ℤ)
    (hk : 0 ≤ k) (hx : k ≤ x i) (hy : k ≤ y i) :
    (spinCorrelation ν x - spinCorrelation ν y) ^ 2 ≤
      spinCorrelation ν (Pi.single i (2 * k)) *
        (spinCorrelation ν (Pi.single i (2 * (x i - k))) +
          spinCorrelation ν (Pi.single i (2 * (y i - k))) -
          2 * spinCorrelation ν (Function.update (y - x) i (x i + y i - 2 * k))) :=
  two_point_reflection_aux ν i x y k hk hx hy

end UniqueCFT
end
