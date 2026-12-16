module

public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Closed graph and uniqueness of a unitary orbit

To identify an orbit it is enough to differentiate at zero on the
vectors of the candidate curve. The squared norm of the difference
has derivative zero at every real time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Diamond.Domain
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {x y : E}

theorem orbit_derivative (h : HasDerivAt (fun t => U.U t x) y 0) (s : ℝ) :
    HasDerivAt (fun t => U.U t x) (U.U s y) s := by
  have hd := mem_generatorDomain_of_hasDerivAt U h
  rw [h.unique (hasDerivAt_energy U hd), map_smul]
  exact hasDerivAt_energy_at U hd s

theorem orbit_closed {ι : Type*} {l : Filter ι} [l.NeBot] {X Y : ι → E}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hd : ∀ᶠ i in l, HasDerivAt (fun t => U.U t (X i)) (Y i) 0) :
    HasDerivAt (fun t => U.U t x) y 0 := by
  have ht : TendstoUniformly (fun i t => U.U t (Y i)) (fun t => U.U t y) l := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hy _ hε] with i hi
    intro t
    rw [dist_eq_norm, ← map_sub, norm_orbit, ← dist_eq_norm, dist_comm]
    exact hi
  have hs := hasDerivAt_of_tendstoUniformly (f := fun i t => U.U t (X i))
    (g := fun t => U.U t x) ht (hd.mono fun _ hi => orbit_derivative hi)
    (fun t => ((U.U t).continuous.tendsto x).comp hx) 0
  rwa [U.zero, one_apply_eq_self] at hs

theorem orbit_curve {f g : ℝ → E}
    (hd : ∀ s, HasDerivAt f (g s) s)
    (hu : ∀ s, HasDerivAt (fun t => U.U t (f s)) (g s) 0) (t : ℝ) :
    U.U t (f 0) = f t := by
  let d := fun s => f s - U.U s (f 0)
  let w := fun s => g s - U.U s (g 0)
  have h (s : ℝ) : HasDerivAt d (w s) s := (hd s).fun_sub (orbit_derivative (hu 0) s)
  have h' (s : ℝ) : HasDerivAt (fun a => U.U a (d s)) (w s) 0 := by
    have hs : HasDerivAt (fun a => U.U a (U.U s (f 0))) (U.U s (g 0)) 0 := by
      have he := ((U.U s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (hu 0)
      change HasDerivAt (fun a => U.U s (U.U a (f 0))) _ _ at he
      apply he.congr_of_eventuallyEq
      exact .of_forall fun a => by
        change (U.U a ∘L U.U s) (f 0) = (U.U s ∘L U.U a) (f 0)
        rw [← U.add, ← U.add, add_comm]
    simpa only [d, map_sub] using (hu s).fun_sub hs
  have hzero (s : ℝ) : HasDerivAt (fun a => ⟪d a, d a⟫_ℂ) 0 s := by
    have hh := HasDerivAt.inner ℂ (h' s) (h' s)
    have hi (a : ℝ) : ⟪U.U a (d s), U.U a (d s)⟫_ℂ = ⟪d s, d s⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      change ⟪d s, ((U.U a).adjoint ∘L U.U a) (d s)⟫_ℂ = _
      rw [U.unitary_left, one_apply_eq_self]
    simp only [hi, U.zero, one_apply_eq_self] at hh
    have eq := hh.unique (hasDerivAt_const _ _)
    simpa only [eq] using HasDerivAt.inner ℂ (h s) (h s)
  have he := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0
  have h0 : d 0 = 0 := by simp only [d, U.zero, one_apply_eq_self, sub_self]
  rw [h0, inner_zero_left] at he
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp he)).symm

end UniqueCFT.Magnetic
end
