module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Orbit.Graph
import UniqueCFT.Conformal.Domain.Mollify
import UniqueCFT.Field.Spectrum.Packet
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recover a strong derivative from weak identities on a common time
window. Integrate against each test vector before invoking totality.
The vectors being tested need not have any a priori orbit regularity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E)

open MeasureTheory UniqueCFT.GNS.Spectrum
open scoped Interval

variable {x y : E} {D : Set E}

private theorem group_apply (s t : ℝ) (x : E) : U.U s (U.U t x) = U.U (s+t) x := by
  rw [U.add, ContinuousLinearMap.comp_apply]

private theorem backward_inner (p x : E) (s : ℝ) :
    ⟪U.U (-s) p, x⟫_ℂ = ⟪p, U.U s x⟫_ℂ := by
  rw [← inner_group U s, group_apply, add_neg_cancel, U.zero, one_apply_eq_self]

private theorem scalar_derivative {p q : E} {s : ℝ}
    (hp : (U.U (-s) p,q) ∈ generatorGraph U) (hq : ⟪U.U (-s) p,y⟫_ℂ = -⟪q,x⟫_ℂ) :
    HasDerivAt (fun t : ℝ => ⟪p,U.U t x⟫_ℂ) ⟪p,U.U s y⟫_ℂ s := by
  have hd : HasDerivAt (fun t : ℝ => U.U (-t) p) (-q) s := by
    have h₀ : HasDerivAt (fun t => U.U t (U.U (-s) p)) q (s-s) := by
      rw [sub_self]
      exact hp
    refine (HasDerivAt.comp_const_sub s s h₀).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => by
      change U.U (-t) p = U.U (s - t) (U.U (-s) p)
      rw [group_apply, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  have he := hd.inner ℂ (hasDerivAt_const s x)
  simp only [inner_zero_right, zero_add, inner_neg_left] at he
  simp only [backward_inner] at he
  exact he.congr_deriv (hq.symm.trans (backward_inner U p y s))

/-- It suffices to test on a family whose complex span is dense. -/
theorem derivative_of_total_pairing
    (hD : ∀ z : E, (∀ p ∈ D, ⟪z,p⟫_ℂ = 0) → z = 0)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ D, ∀ s : ℝ, |s| < δ →
      ∃ q, (U.U s p,q) ∈ generatorGraph U ∧ ⟪U.U s p,y⟫_ℂ = -⟪q,x⟫_ℂ) :
    HasDerivAt (fun t => U.U t x) y 0 := by
  obtain ⟨δ,hδ,hh⟩ := h
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((U.continuous y).intervalIntegrable (0 : ℝ) 0)
    ((U.continuous y).stronglyMeasurableAtFilter _ _) (U.continuous y).continuousAt
  rw [U.zero, one_apply_eq_self] at hi
  refine (hi.add_const x).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  change U.U t x = (∫ s in (0:ℝ)..t, U.U s y) + x
  apply sub_eq_zero.mp
  refine hD _ fun p hp => ?_
  have hd (s : ℝ) (hs : s ∈ [[0,t]]) :
      HasDerivAt (fun a => ⟪p,U.U a x⟫_ℂ) ⟪p,U.U s y⟫_ℂ s := by
    have hs' : s ∈ Set.Ioo (-δ) δ :=
      Set.ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr hδ,hδ⟩ ht hs
    obtain ⟨q,hp',hq⟩ := hh p hp (-s) (by rw [abs_neg]; exact abs_lt.mpr hs')
    exact scalar_derivative U hp' hq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ⟪p,U.U s x⟫_ℂ) (f' := fun s => (innerSL ℂ p) (U.U s y)) hd
    (((innerSL ℂ p).continuous.comp (U.continuous y)).intervalIntegrable _ _)
  rw [(innerSL ℂ p).intervalIntegral_comp_comm ((U.continuous y).intervalIntegrable 0 t),
    U.zero, one_apply_eq_self] at he
  change ⟪p,∫ s in (0:ℝ)..t, U.U s y⟫_ℂ = ⟪p,U.U t x⟫_ℂ - ⟪p,x⟫_ℂ at he
  rw [← inner_conj_symm, inner_sub_right, inner_add_right, he, sub_add_cancel, sub_self, map_zero]

/-- Dense test domains in particular give the same strong derivative. -/
theorem derivative_of_local_pairing (hD : Dense D)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ D, ∀ s : ℝ, |s| < δ →
      ∃ q, (U.U s p,q) ∈ generatorGraph U ∧ ⟪U.U s p,y⟫_ℂ = -⟪q,x⟫_ℂ) :
    HasDerivAt (fun t => U.U t x) y 0 :=
  derivative_of_total_pairing U (D := D) (fun _ hz => hD.eq_zero_of_inner_left ℂ hz) h

theorem dense_generatorDomain : Dense U.generatorDomain := by
  let β : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := β.normed volume
  have hf : ContDiff ℝ 1 f := β.contDiff_normed
  have hc : HasCompactSupport f := β.hasCompactSupport_normed
  have hi : ∫ t, f t = 1 := β.integral_normed
  intro z
  refine mem_closure_of_tendsto (window_tendsto U hf.continuous hc hi z) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact window_mem U hf hc hr.ne' z

/-- The weak identity on the whole graph implies a strong derivative. -/
theorem derivative_of_generator_pairing {x y : E}
    (h : ∀ p q : E, (p,q) ∈ generatorGraph U → ⟪p,y⟫_ℂ = -⟪q,x⟫_ℂ) :
    HasDerivAt (fun t : ℝ => U.U t x) y 0 := by
  refine derivative_of_local_pairing U (dense_generatorDomain U)
    ⟨1, zero_lt_one, fun p hp s _ => ?_⟩
  have h₁ := (U.U s).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0
    (hasDerivAt_energy U hp)
  have hg : (U.U s p,U.U s (Complex.I • energy U p)) ∈ generatorGraph U := by
    rw [mem_generatorGraph]
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change U.U t (U.U s p) = U.U s (U.U t p)
    rw [group_apply, group_apply, add_comm]
  exact ⟨_, hg, h _ _ hg⟩

/-- Skew-adjointness in graph form with the derivative convention. -/
theorem generatorGraph_iff_pairing (x y : E) :
    (x,y) ∈ generatorGraph U ↔
      ∀ p q : E, (p,q) ∈ generatorGraph U → ⟪p,y⟫_ℂ = -⟪q,x⟫_ℂ := by
  refine ⟨fun hx p q hp => ?_, derivative_of_generator_pairing U⟩
  have hd := ((mem_generatorGraph U p q).mp hp).inner ℂ ((mem_generatorGraph U x y).mp hx)
  simp only [inner_group, U.zero, one_apply_eq_self] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

end StressTensor.IsingIII.WardCharge.Observable.Local
end
