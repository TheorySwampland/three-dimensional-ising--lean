module

public import UniqueCFT.Analysis.ConcaveArm.Series
public import UniqueCFT.Geometry.LoopColumn
public import UniqueCFT.Geometry.LoopExperiment
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith

/-!
# Removing a whole end segment

The cost of the whole segment is controlled in a single sweep. There
is no summation of a possibly nonintegrable modulus over small angles.
The mesh threshold can depend on both fixed ends of the segment.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Real Set
open scoped Topology

variable {Ω X Ω' X' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {l : Filter ι} {m : Filter κ} {y z : ι × κ → ℝ}

/-- The modulus version of the physical window estimate. The interval
bound is one-sided and may be supplied as an upper limit. -/
structure Collar (Ω X : Type*) [MeasurableSpace Ω] {ι κ : Type*}
    (l : Filter ι) (m : Filter κ) (y : ι × κ → ℝ) where
  column : κ → LoopColumn Ω X
  angle : ι → ℝ
  error : ℝ → ℝ
  small : Tendsto angle l (𝓝[>] 0)
  vanishes : Tendsto error (𝓝[>] 0) (𝓝 0)
  interval : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ δ ∈ Ioc 0 b, ∀ t > error b,
    ∀ᶠ k in m, (column k).fixed b - (column k).fixed δ < t
  measured : ∀ᶠ ik in l.curry m, (column ik.2).Sample (angle ik.1) (y ik)

namespace Collar

def fixed (p : Collar Ω X l m y) (k : κ) (b : ℝ) := (p.column k).fixed b

/-- Specialize a whole-interval upper bound to the secant modulus
of the two-arm contact cost. -/
def of_arms (f : κ → LoopColumn Ω X) {F : ℝ → ℝ} {a : ι → ℝ} {C A c : ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hC : 0 < C)
    (hc : HasDerivWithinAt F c (Ici 0) 0)
    (hu : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ δ ∈ Ioc 0 b, ∀ t > A * ConcaveArm.modulus F c (C*b),
      ∀ᶠ k in m, (f k).fixed b - (f k).fixed δ < t)
    (hs : ∀ᶠ ik in l.curry m, (f ik.2).Sample (a ik.1) (y ik)) :
    Collar Ω X l m y where
  column := f
  angle := a
  error b := A * ConcaveArm.modulus F c (C*b)
  small := ha
  interval := hu
  measured := hs
  vanishes := by
    have ht : Tendsto (fun b => C*b) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).mono
        fun _ hb => mul_pos hC hb⟩
      have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [id_eq, mul_zero] using ht.const_mul C
    simpa only [Function.comp_def, mul_zero] using
      ((ConcaveArm.modulus_tendsto hc).comp ht).const_mul A

theorem delete (p : Collar Ω X l m y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ ik in l.curry m, |y ik - p.fixed ik.2 b| < ε := by
  filter_upwards [p.interval, p.vanishes.eventually_lt_const hε, self_mem_nhdsWithin,
    Ioc_mem_nhdsGT pi_pos] with b hb he (h₀ : 0 < b) (hπ : b ∈ Ioc 0 π)
  apply eventually_curry_iff.mpr
  filter_upwards [p.small.eventually (Ioc_mem_nhdsGT h₀), eventually_curry_iff.mp p.measured]
    with i (hi : p.angle i ∈ Ioc 0 b) hi'
  have hlo : p.angle i / 4 ∈ Ioc 0 b := ⟨by linarith [hi.1], by linarith [hi.2]⟩
  filter_upwards [hi', hb _ hlo ε he] with k hk hk'
  obtain ⟨hl, hr, _⟩ := hk.bounds ⟨hi.1, hi.2.trans hπ.2⟩
  have hu := (p.column k).mono
    (show p.angle i / 3 ∈ Ioc 0 π from ⟨by linarith [hi.1], by linarith [hi.2, hπ.2]⟩)
    hπ (by linarith [hi.2])
  rw [fixed, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hr.trans hu))]
  exact lt_of_le_of_lt (sub_le_sub_left hl _) hk'

theorem difference (p : Collar Ω X l m y) (q : Collar Ω' X' l m z)
    (he : ∀ᶠ b in 𝓝[>] (0:ℝ), Tendsto (fun k => p.fixed k b - q.fixed k b) m (𝓝 0)) :
    Tendsto (fun ik => y ik - z ik) (l.curry m) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨b, hp, hq, hb⟩ := ((p.delete h₃).and ((q.delete h₃).and he)).exists
  have hm : Tendsto (Prod.snd : ι × κ → κ) (l.curry m) m := tendsto_snd.mono_left curry_le_prod
  filter_upwards [hp, hq, hm.eventually (Metric.tendsto_nhds.mp hb _ h₃)] with ik h₁ h₂ h
  rw [Real.dist_eq, sub_zero] at h ⊢
  rw [abs_sub_comm] at h₂
  have hh := abs_sub_le (y ik) (p.fixed ik.2 b) (z ik)
  have ht := abs_sub_le (p.fixed ik.2 b) (q.fixed ik.2 b) (z ik)
  linarith only [h₁, h₂, h, hh, ht]

end Collar

/-- Two experiments can use distinct moduli and distinct probability
spaces. The common comparison is made at a fixed interior angle. -/
theorem LoopExperiment.difference_of_collars {A A' : Type*}
    [MeasurableSpace A] [MeasurableSpace A'] {M N : ι × κ → ℝ}
    (e : LoopExperiment A (l.curry m) M) (e' : LoopExperiment A' (l.curry m) N)
    (p : Collar Ω X l m e.observable) (q : Collar Ω' X' l m e'.observable)
    (he : ∀ᶠ b in 𝓝[>] (0:ℝ), Tendsto (fun k => p.fixed k b - q.fixed k b) m (𝓝 0)) :
    Tendsto (fun ij => M ij - N ij) (l.curry m) (𝓝 0) :=
  e.difference e' (p.difference q he)

end UniqueCFT.Geometry
end
