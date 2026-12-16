module

public import UniqueCFT.Analysis.Modular.Reverse.Pairing
public import UniqueCFT.Conformal.Modular.Inclusion.Strip
public import UniqueCFT.Conformal.Modular.Borchers

/-!
# Scale covariance and a local overlap imply half-sided invariance

On the lower strip boundary the smoothed scalar coefficient is
constant by scale covariance. Uniqueness gives the upper value.
The resulting identity on the standard real space propagates
invariance from a single cyclic local piece.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Complex Borchers
open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S T : StandardSubspace E} {V : ℂ → E →L[ℂ] E}

theorem edge_of_covariance (h : Family V strip)
    (hc : ∀ t : ℝ, ∀ x, V t (motion S t x) = motion S t (V 0 x)) :
    Edge S (V 0) (V (π * I)) := by
  apply edge_of_smooth
  intro x hx y hy
  have hd := (h.restrict punctured_le).amplitude_hol S x y
  have hk : ContinuousOn (amplitude S V x y) strip :=
    ((pairing S).continuous.comp (orbit_differentiable S x).continuous).continuousOn.clm_apply
      (h.continuous_apply (orbit_differentiable S y).continuous.continuousOn)
  have he (t : ℝ) : amplitude S V x y t =
      ⟪polar S (zeroOperator S x),V 0 (zeroOperator S y)⟫_ℂ := by
    rw [amplitude, orbit_base, orbit_base, hc, polar_motion, (motion S _).inner_map_map]
  have h0 := he 0
  rw [ofReal_zero] at h0
  have ht := Inclusion.strip_top hd hk (fun t => (he t).trans h0.symm)
  have hf := ht.trans h0
  have htop (v : E) (hv : v ∈ S.toClosedSubmodule) :
      Borchers.orbit S (π * I) v = polar S (zeroOperator S v) := by
    have hh := orbit_top_real S 0 hv
    rwa [orbit_base, motion_zero, ofReal_zero, zero_add] at hh
  rw [amplitude, htop _ hx, htop _ hy, polar_twice] at hf
  exact hf.symm

open Geometry.Wedge Diamond.Domain

variable {U : Flow (Motion E)} {A : TubeAxis E} {z : ℝ}

theorem edge_of_scale (ht : ∀ s : ℝ, ∀ x, A.act s x = U s x)
    (hs : ∀ s t : ℝ, unitary S s * U t = U (Real.exp s*t) * unitary S s)
    (hz : 0 ≤ z) :
    Edge S (A.act z) (A.act (-z)) := by
  have hp := (positive_of_tube ht).strip_family hz
  have hh : ∀ t : ℝ, ∀ x, A.act (Complex.exp t * z) (motion S t x) =
      motion S t (A.act (Complex.exp 0 * z) x) := by
    intro t x
    rw [Complex.exp_zero, one_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ht, ht]
    exact DFunLike.congr_fun (hs t z).symm x
  have he := edge_of_covariance hp hh
  simpa only [Complex.exp_zero, one_mul, exp_pi_mul_I, neg_one_mul] using he

theorem invariant_of_scale (ht : ∀ s : ℝ, ∀ x, A.act s x = U s x)
    (hs : ∀ s t : ℝ, unitary S s * U t = U (Real.exp s*t) * unitary S s)
    (hz : 0 ≤ z) (hi : T.toClosedSubmodule ≤ S.toClosedSubmodule)
    (hl : ∀ y ∈ T.toClosedSubmodule, U z y ∈ S.toClosedSubmodule) :
    ∀ y ∈ S.toClosedSubmodule, U z y ∈ S.toClosedSubmodule := by
  have he := edge_of_scale ht hs hz
  have hm : ∀ y ∈ T.toClosedSubmodule, A.act z y ∈ S.toClosedSubmodule := by
    simpa only [ht] using hl
  simpa only [ht] using (he.transfer hi hm).2

end UniqueCFT.Modular.Reverse
end
