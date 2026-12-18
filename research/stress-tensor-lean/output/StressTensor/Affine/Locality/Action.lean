module

public import StressTensor.Affine.Locality.Realization
public import StressTensor.Affine.Locality.Velocity
import Mathlib.Tactic.Abel

/-! Abstract action on a velocity. This separates the finite geometry
from the choice of spin projection or common Gaussian channels. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D : Finset Site} {s : ℕ} {α d H l N C : ℝ}

/-- Relations specify which adjacent settings share the coupling.
They do not require a simultaneous coupling of all four reports. -/
structure Action (ν : CriticalState) (D : Finset Site) (μ : Measure Ω)
    (s : ℕ) (α d l H N C : ℝ) where
  run : Setting D → Velocity →ₗ[ℝ] (Ω → ℝ)
  link : Setting D → Setting D → Prop
  congr : ∀ q : Setting D, ∀ u v : Velocity, (∀ i ∈ D, q.b i ≠ 0 → u i = v i) →
    run q u = run q v
  single : ∀ q : Setting D, Allowed ν s d q →
    ∀ (o : Site) (u : Velocity), Small o s l H u → L2Bound μ (run q u) C
  paired : ∀ q q' : Setting D, Allowed ν s d q → Allowed ν s d q' → link q q' →
    ∀ (T : Finset Site) (p o : Site) (m : ℕ), 2*s ≤ m → Match q q' T →
    Band o p m T → Full ν s α D q.b p m →
    ∀ (u : Velocity), Small o s l H u →
      L2Bound μ (run q' u - run q u) (C * ((m:ℝ)/s)^(-N))

def Evaluation.action (R : Evaluation ν D μ) (h : Patch ν s α d l H N C)
    (hs : 0 < s) (hl : l ≤ 1) : Action ν D μ s α d l H N C where
  run := R.run
  link := R.Bridge
  congr := R.congr
  single q hq o u hu := R.single q u C (h.single q hq o u hu)
  paired _ _ hq hq' hb _ _ _ _ hm ht hband hf _ hu :=
    R.paired h hs hl hq hq' hb hm ht hband hf hu

namespace Action

variable (R : Action ν D μ s α d l H N C)

def rectangle (a b c f : Setting D) : Velocity →ₗ[ℝ] (Ω → ℝ) :=
  (R.run f - R.run c) - (R.run b - R.run a)

theorem rectangle_apply (a b c f : Setting D) (v : Velocity) :
    R.rectangle a b c f v = (R.run f v - R.run c v) - (R.run b v - R.run a v) := rfl

theorem rectangle_swap (a b c f : Setting D) :
    R.rectangle a b c f = R.rectangle a c b f := by
  unfold rectangle
  abel

theorem rectangle_congr (a b c f : Setting D) {u v : Velocity}
    (h : ∀ i ∈ D, u i = v i) : R.rectangle a b c f u = R.rectangle a b c f v := by
  have he (q : Setting D) := R.congr q u v fun i hi _ => h i hi
  rw [rectangle_apply, rectangle_apply, he, he, he, he]

theorem crude {a b c f : Setting D} (ha : Allowed ν s d a) (hb : Allowed ν s d b)
    (hc : Allowed ν s d c) (hf : Allowed ν s d f)
    {o : Site} {u : Velocity} (hu : Small o s l H u) :
    L2Bound μ (R.rectangle a b c f u) (4*C) := by
  rw [show 4*C = (C + C) + (C + C) by ring]
  exact ((R.single f hf o u hu).sub (R.single c hc o u hu)).sub
    ((R.single b hb o u hu).sub (R.single a ha o u hu))

theorem zero_off {q : Setting D} {u : Velocity} (hu : ∀ i ∈ D, q.b i ≠ 0 → u i = 0) :
    R.run q u = 0 := by
  rw [R.congr q u 0 hu, map_zero]

end Action

end StressTensor.Affine.Locality
end
